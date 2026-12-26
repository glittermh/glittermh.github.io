#!/usr/bin/env python3
"""Sync new @glitterMH short video tweets from xitter.cf into Glitter (영상 → 트위터).

Companion to sync_twitter.py for the `영상 → 트위터` tab. Standard library +
Pillow + ffmpeg/ffprobe (Pillow and ffmpeg are only needed when a new video is
actually processed).

Source
  https://xitter.cf/glitterMH  (Nitter-style HTML). Page 1 lists the latest ~20
  tweets; the "Load more" link carries a `cursor` for page 2. The script reads
  page 1 and, only while no known video tweet (one already in #tw-vid-data) has
  been reached, follows the cursor to page 2 (capped at --max-pages, default 2).

Selection rules
  * The tweet id (status_id) must not already be in index.html's #tw-vid-data.
  * Retweets are skipped; only @glitterMH's own tweets (including quote tweets)
    count, and media inside a quoted tweet is ignored (own videos only).
  * Videos longer than 95 seconds are skipped (duration is probed from the
    source URL first, so long videos are never downloaded).
  * Tweets advertising a YouTube fancam (body contains `직캠` or `youtu.be`)
    are skipped.

What a new tweet becomes
  * Each own video <= 95s is downloaded and transcoded to H.264 / yuv420p,
    1080p max short side, +faststart (CRF 24, retried at CRF 28 when the first
    pass is not smaller than the source; 4K60 inputs are split into segments
    and concatenated so a single ffmpeg process stays under the 300 CPU-s
    limit). A poster JPEG (q85, <=1280px) is made from the video thumbnail.
    Both are uploaded to Cloudflare R2 bucket `glittermh-media`
    (/workspace/.secrets/r2.json) at tw-videos/{id}_{idx}.mp4 and
    tw-videos/{id}_{idx}.jpg and verified via the public r2.dev URL.
  * An entry {"id","d","ts","t","u","rt","fav","videos","cat"} is added to the
    <script id="tw-vid-data" type="application/json"> array in index.html and
    kept sorted by (d, ts) descending; the `전체 (N)` chip is recounted.
      d   event date from the body YYMMDD code (e.g. 261225), else a body
          `YYYY년 M월 D일` date, else the tweet's UTC date (YYYYMMDD)
      ts  tweet time in UTC, `YYYY-MM-DDTHH:MM:SS`
      t   tweet text cleaned the same way as existing entries (hashtags
          removed, leading date code removed, whitespace collapsed)
      u   https://x.com/glitterMH/status/{id}
      videos  [{"v": "tw-videos/{id}_{idx}.mp4",
                "p": "tw-videos/{id}_{idx}.jpg",
                "dur": <seconds>, "w": <out w>, "h": <out h>}, ...]
      cat first-pass schedule tag from the same keyword rules as the page's
          TL_TAG_RULES (팬파티 -> 콘서트); "" when no keyword matches (left
          untagged for ?admin=1)
  * index.html is only rewritten when something actually changed. This script
    never writes Cloudflare KV — it only touches R2 and index.html.

Modes / exit codes
  default      add new video tweets (transcode + R2 upload + update index.html);
               exit 0, or 2 when the timeline could not be fetched/parsed or a
               candidate's media failed (it will be retried next run).
  --dry-run    report what would be added; never downloads/uploads/writes;
               exit 0 (2 on error).
  --check      report new short video tweets; never writes. exit 0 if >=1 new
               tweet is found, exit 1 if there is nothing new (unchanged),
               exit 2 on a fetch/parse error.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import hmac
import http.client
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from html.parser import HTMLParser
from pathlib import Path

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------
PROFILE_URL = "https://xitter.cf/glitterMH"
USERNAME = "glitterMH"
STATUS_URL = f"https://x.com/{USERNAME}/status/{{sid}}"
DEFAULT_MAX_PAGES = 2
PAGE_DELAY = 1.5        # seconds between paginated requests
POSTER_TIMEOUT = 60

SITE_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_INDEX = SITE_ROOT / "index.html"
R2_VIDEO_PREFIX = "tw-videos"
PUBLIC_BASE = "https://pub-4124d245d79b455bb1aae1919f545545.r2.dev/"
R2_SECRETS = Path(os.environ.get("GLITTER_R2_SECRETS", "/workspace/.secrets/r2.json"))
R2_CACHE_CONTROL = "public, max-age=31536000"

MAX_DUR = 95.0
POSTER_MAX_EDGE = 1280
POSTER_QUALITY = 85
SCALE_FILTER = "scale='if(gt(iw,ih),-2,min(1080,iw))':'if(gt(iw,ih),min(1080,ih),-2)'"

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
)
BASE_HEADERS = {
    "User-Agent": UA,
    "Accept-Language": "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7",
}

TW_VID_DATA_RE = re.compile(
    r'(<script id="tw-vid-data" type="application/json">)(.*?)(</script>)', re.S
)
TWVID_TOTAL_RE = re.compile(
    r'(<button class="chip[^"]*" data-twvfilter="all" type="button">전체 \()\d+(\)</button>)'
)

# Body date code: YYMMDD, optionally with a range end `-16` / `~16`.
EVENT_RE = re.compile(r"(?<!\d)(\d{2})(\d{2})(\d{2})(?:\s*[-~–]\s*(\d{1,2}))?(?!\d)")
KO_DATE_RE = re.compile(r"(\d{4})\s*년\s*(\d{1,2})\s*월\s*(\d{1,2})\s*일")

# xitter tweet-date title, e.g. "Dec 12, 2026 · 10:41 AM UTC"
TWEET_DT_RE = re.compile(
    r"([A-Z][a-z]{2})\s+(\d{1,2}),\s*(\d{4})\s*[·•]\s*(\d{1,2}):(\d{2})\s*([AP]M)\s*UTC"
)
MONTHS = {
    "Jan": 1, "Feb": 2, "Mar": 3, "Apr": 4, "May": 5, "Jun": 6,
    "Jul": 7, "Aug": 8, "Sep": 9, "Oct": 10, "Nov": 11, "Dec": 12,
}

VOID_TAGS = {
    "area", "base", "br", "col", "embed", "hr", "img", "input", "link",
    "meta", "param", "source", "track", "wbr",
}

# ---------------------------------------------------------------------------
# First-pass schedule tag rules (must mirror GLITTER's TL_TAG_RULES in
# index.html: 공항 / 출퇴 checked first, then etc · 팬싸 · 콘서트 · 행사 · 출퇴.
# 팬파티 -> 콘서트; no keyword -> "" (untagged).
# ---------------------------------------------------------------------------
AIRPORT_KEYWORDS = ["공항", "출국", "입국", "귀국"]
COMMUTE_KEYWORDS = ["출근", "퇴근", "출퇴"]
TAG_RULES: list[tuple[str, list[str]]] = [
    ("etc", ["미팬", "미니팬미팅"]),
    ("팬싸", ["팬싸", "사인회", "대면"]),
    ("콘서트", [
        "콘서트", "팬콘", "막콘", "사첵", "사운드체크", "투어",
        "beyond your memories", "luvity games", "viti festa",
        "date to crave", "sonorous", "masterpiece", "팬파티",
    ]),
    ("행사", [
        "행사", "페스티벌", "드림콘서트", "kcon", "케이콘", "쇼케이스",
        "시상식", "가요대제전", "가요대전", "가요대축제",
        "뮤직뱅크 글로벌", "아육대", "축제", "워터밤", "뮤뱅", "음중",
        "인가", "엠카", "더쇼", "쇼챔", "음방", "방송", "공방", "시구",
    ]),
    ("출퇴", ["출근", "퇴근", "출퇴"]),
]


def log(msg: str) -> None:
    print(msg, flush=True)


def auto_tag(text: str) -> str:
    """First-pass schedule tag from tweet text; '' when no rule matches."""
    t = (text or "").lower()
    if not t:
        return ""
    if any(k.lower() in t for k in AIRPORT_KEYWORDS):
        return "공항"
    if any(k.lower() in t for k in COMMUTE_KEYWORDS):
        return "출퇴"
    for tag, keywords in TAG_RULES:
        if any(k.lower() in t for k in keywords):
            return tag
    return ""


# ---------------------------------------------------------------------------
# HTTP helpers
# ---------------------------------------------------------------------------
def http_get(url: str, tries: int = 3, timeout: int = 40, headers: dict | None = None):
    """GET a URL with simple retries on transient failures (5xx, 429, network).

    Returns (status, final_url, body_bytes).
    """
    hdrs = dict(BASE_HEADERS)
    if headers:
        hdrs.update(headers)
    last_err: Exception | None = None
    for attempt in range(1, tries + 1):
        try:
            req = urllib.request.Request(url, headers=hdrs)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.status, resp.geturl(), resp.read()
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code < 500 and e.code != 429:
                raise
        except Exception as e:  # URLError, timeout, connection reset ...
            last_err = e
        wait = 2 * attempt
        log(f"  fetch failed ({attempt}/{tries}) {url}: {last_err}; retrying in {wait}s")
        time.sleep(wait)
    raise RuntimeError(f"GET {url} failed after {tries} tries: {last_err}") from last_err


# ---------------------------------------------------------------------------
# Timeline HTML parser (stdlib only) — own videos only, quote subtree ignored
# ---------------------------------------------------------------------------
class _TimelineParser(HTMLParser):
    """Extract timeline items and the 'Load more' link from xitter HTML.

    Each item: {"id", "date_title", "content", "videos", "pinned", "has_quote",
                "rt", "fav", "author", "is_retweet"}.
    Anything inside <div class="quote ..."> is ignored, so only @glitterMH's
    own video attachments are collected.
    """

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.items: list[dict] = []
        self.load_more_href: str | None = None
        self._stack: list[tuple[str, set[str]]] = []
        self._item: dict | None = None
        self._item_level = 0
        self._content_level: int | None = None
        self._attach_level: int | None = None
        self._date_level: int | None = None
        self._stats_level: int | None = None
        self._quote_level: int | None = None
        self._video_level: int | None = None
        self._cur_video: dict | None = None
        self._more_level: int | None = None
        self._stat_level: int | None = None
        self._stat_kind: str | None = None
        self._stat_parts: list[str] = []
        self._content_parts: list[str] = []

    @staticmethod
    def _classes(attrs: dict) -> set[str]:
        return set((attrs.get("class") or "").split())

    def _reset_item_state(self) -> None:
        self._content_level = None
        self._attach_level = None
        self._date_level = None
        self._stats_level = None
        self._quote_level = None
        self._video_level = None
        self._cur_video = None
        self._stat_level = None
        self._stat_kind = None
        self._stat_parts = []
        self._content_parts = []

    def _finish_stat(self) -> None:
        if self._item is not None and self._stat_kind in ("rt", "fav"):
            self._item[self._stat_kind] = parse_stat_count("".join(self._stat_parts))
        self._stat_level = None
        self._stat_kind = None
        self._stat_parts = []

    def _finish_item(self) -> None:
        if self._item is None:
            return
        self._item["content"] = "".join(self._content_parts).strip()
        self.items.append(self._item)
        self._item = None
        self._reset_item_state()

    # -- HTMLParser API ---------------------------------------------------
    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        classes = self._classes(d)
        if tag == "br" and self._item is not None and self._content_level is not None:
            self._content_parts.append("\n")
        if tag not in VOID_TAGS:
            self._stack.append((tag, classes))
        level = len(self._stack)

        if self._more_level is None and "show-more" in classes and "timeline-item" not in classes:
            self._more_level = level
        if tag == "a" and self._more_level is not None and self.load_more_href is None:
            href = d.get("href") or ""
            if href:
                self.load_more_href = href

        if self._item is None:
            if "timeline-item" in classes:
                self._item = {
                    "id": None,
                    "date_title": "",
                    "content": "",
                    "videos": [],
                    "pinned": False,
                    "has_quote": False,
                    "rt": 0,
                    "fav": 0,
                    "author": "",
                    "is_retweet": "retweet" in classes,
                }
                self._item_level = level
                self._reset_item_state()
                for c in classes:
                    if c.startswith("author-"):
                        self._item["author"] = c[len("author-"):]
            return

        # --- inside a timeline item ---
        in_quote = self._quote_level is not None
        if "quote" in classes and not in_quote:
            self._quote_level = level
            self._item["has_quote"] = True
            return
        if in_quote:
            return

        if "pinned" in classes:
            self._item["pinned"] = True
        if tag == "a" and "tweet-link" in classes and self._item["id"] is None:
            m = re.search(r"/status/(\d+)", d.get("href") or "")
            if m:
                self._item["id"] = m.group(1)
        elif "tweet-date" in classes:
            self._date_level = level
        elif tag == "a" and self._date_level is not None and not self._item["date_title"]:
            title = d.get("title") or ""
            if title:
                self._item["date_title"] = title
        elif "tweet-content" in classes:
            self._content_level = level
        elif "tweet-stats" in classes:
            self._stats_level = level
        elif self._stats_level is not None:
            if "tweet-stat" in classes and self._stat_level is None:
                self._stat_level = level
                self._stat_kind = None
                self._stat_parts = []
            elif tag == "span" and "icon-retweet" in classes:
                self._stat_kind = "rt"
            elif tag == "span" and "icon-heart" in classes:
                self._stat_kind = "fav"
        elif "attachments" in classes:
            self._attach_level = level
        elif self._attach_level is not None:
            if tag == "video":
                vid = {"src": "", "poster": d.get("poster") or ""}
                self._item["videos"].append(vid)
                self._cur_video = vid
                self._video_level = level
            elif tag == "source" and self._cur_video is not None and not self._cur_video["src"]:
                src = d.get("src") or ""
                if src:
                    self._cur_video["src"] = src

    def handle_startendtag(self, tag, attrs):
        # <img />, <br/>, <source /> never open a scope
        if tag == "source" and self._item is not None and self._quote_level is None:
            if self._attach_level is not None and self._cur_video is not None and not self._cur_video["src"]:
                d = dict(attrs)
                src = d.get("src") or ""
                if src:
                    self._cur_video["src"] = src
        return

    def handle_data(self, data):
        if self._item is not None and self._content_level is not None:
            self._content_parts.append(data)
        if self._item is not None and self._stat_level is not None and self._stat_kind is not None:
            self._stat_parts.append(data)

    def handle_endtag(self, tag):
        if tag in VOID_TAGS or not self._stack:
            return
        # Find the matching open tag (tolerate minor mis-nesting).
        idx = len(self._stack) - 1
        while idx >= 0 and self._stack[idx][0] != tag:
            idx -= 1
        if idx < 0:
            return
        while len(self._stack) > idx:
            t, classes = self._stack.pop()
            level = len(self._stack) + 1
            if self._item is not None:
                if "quote" in classes and self._quote_level == level:
                    self._quote_level = None
                if t == "div" and "tweet-content" in classes and self._content_level == level:
                    self._content_level = None
                if t == "div" and "attachments" in classes and self._attach_level == level:
                    self._attach_level = None
                if t == "div" and "tweet-stats" in classes and self._stats_level == level:
                    self._stats_level = None
                    self._stat_level = None
                    self._stat_kind = None
                    self._stat_parts = []
                if self._date_level == level:
                    self._date_level = None
                if self._stat_level == level:
                    self._finish_stat()
                if t == "video" and self._video_level == level:
                    self._cur_video = None
                    self._video_level = None
                if "timeline-item" in classes and self._item_level == level:
                    self._finish_item()
            if "show-more" in classes and self._more_level == level:
                self._more_level = None


def parse_stat_count(text: str) -> int:
    """'1,312' -> 1312, '1.2K' -> 1200, '' -> 0."""
    t = (text or "").strip().replace(",", "").replace("\u00a0", "")
    if not t:
        return 0
    m = re.match(r"^(\d+(?:\.\d+)?)\s*([KkMm]?)$", t)
    if not m:
        return 0
    val = float(m.group(1))
    suffix = m.group(2).lower()
    if suffix == "k":
        val *= 1_000
    elif suffix == "m":
        val *= 1_000_000
    return int(round(val))


def parse_timeline(page_html: str) -> tuple[list[dict], str | None]:
    """Return (items, load_more_href) from one xitter profile page."""
    parser = _TimelineParser()
    parser.feed(page_html)
    parser.close()
    if parser._item is not None:  # unclosed last item
        parser._finish_item()
    items = [it for it in parser.items if it.get("id")]
    return items, parser.load_more_href


# ---------------------------------------------------------------------------
# Tweet field helpers
# ---------------------------------------------------------------------------
def parse_tweet_datetime(date_title: str) -> dt.datetime | None:
    """'Dec 12, 2026 · 10:41 AM UTC' -> naive UTC datetime."""
    t = re.sub(r"\s+", " ", (date_title or "").replace("\xa0", " ")).strip()
    m = TWEET_DT_RE.search(t)
    if m:
        mon = MONTHS.get(m.group(1))
        if not mon:
            return None
        hour = int(m.group(4)) % 12 + (12 if m.group(6) == "PM" else 0)
        try:
            return dt.datetime(int(m.group(3)), mon, int(m.group(2)), hour, int(m.group(5)))
        except ValueError:
            return None
    # Tolerate 24h times without AM/PM.
    m = re.search(r"([A-Z][a-z]{2})\s+(\d{1,2}),\s*(\d{4})\s*[·•]\s*(\d{1,2}):(\d{2})\s*UTC", t)
    if m and MONTHS.get(m.group(1)):
        try:
            return dt.datetime(
                int(m.group(3)), MONTHS[m.group(1)], int(m.group(2)),
                int(m.group(4)), int(m.group(5)),
            )
        except ValueError:
            return None
    return None


def find_event_date(text: str) -> str | None:
    """First valid YYMMDD date code in the text -> 'YYYYMMDD'."""
    for m in EVENT_RE.finditer(text or ""):
        yy, mm, dd = int(m.group(1)), int(m.group(2)), int(m.group(3))
        year = 2000 + yy
        if not (2020 <= year <= 2039 and 1 <= mm <= 12 and 1 <= dd <= 31):
            continue
        try:
            dt.date(year, mm, dd)
        except ValueError:
            continue
        return f"{year:04d}{mm:02d}{dd:02d}"
    return None


def find_ko_date(text: str) -> str | None:
    """'2026년 12월 25일' -> '20261225'."""
    m = KO_DATE_RE.search(text or "")
    if not m:
        return None
    y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if not (2020 <= y <= 2039):
        return None
    try:
        dt.date(y, mo, d)
    except ValueError:
        return None
    return f"{y:04d}{mo:02d}{d:02d}"


def clean_text(content: str) -> str:
    c = content or ""
    c = re.sub(r"#\S+", "", c)
    c = re.sub(r"^\s*\d{6}(?:\s*[-~–]\s*\d{1,2})?\s*", "", c)
    c = re.sub(r"\s+", " ", c).strip()
    return c


def tweet_to_candidate(raw: dict) -> tuple[dict | None, str]:
    """Apply the own-video / text rules to one parsed timeline item.

    Returns (candidate, reason). `candidate` is None when the tweet is skipped;
    `reason` is a short explanation for logs. Durations are probed later.
    """
    sid = raw.get("id") or ""
    if not sid:
        return None, "missing id"
    if raw.get("is_retweet"):
        return None, "retweet"
    author = (raw.get("author") or "").strip()
    if author and author.lower() != USERNAME.lower():
        return None, f"not @{USERNAME} (author {author})"

    content = raw.get("content") or ""
    low = content.lower()
    if "직캠" in content or "youtu.be" in low:
        return None, "YouTube fancam promo (직캠/youtu.be)"

    videos: list[dict] = []
    seen_src: set[str] = set()
    for v in (raw.get("videos") or []):
        src = (v.get("src") or "").strip()
        if not src or src in seen_src:
            continue
        seen_src.add(src)
        videos.append({"src": src, "poster": v.get("poster") or ""})
    if not videos:
        if raw.get("has_quote"):
            return None, "quote only (no own video)"
        return None, "no own video"

    release = parse_tweet_datetime(raw.get("date_title") or "")
    if release is None:
        release = dt.datetime.now(dt.timezone.utc).replace(tzinfo=None)
    ts = release.strftime("%Y-%m-%dT%H:%M:%S")
    d = find_event_date(content) or find_ko_date(content) or release.strftime("%Y%m%d")
    text = clean_text(content)
    cat = auto_tag(text)

    cand = {
        "id": sid,
        "d": d,
        "ts": ts,
        "t": text,
        "u": STATUS_URL.format(sid=sid),
        "rt": int(raw.get("rt") or 0),
        "fav": int(raw.get("fav") or 0),
        "cat": cat,
        "_videos": videos,
        "_has_quote": bool(raw.get("has_quote")),
        "_pinned": bool(raw.get("pinned")),
    }
    return cand, "ok"


# ---------------------------------------------------------------------------
# Duration probe + index.html tw-vid-data read / write
# ---------------------------------------------------------------------------
def probe_duration(src: str, timeout: int = 35) -> float | None:
    """Read a remote video's duration with ffprobe (HTTP range reads only)."""
    try:
        r = subprocess.run(
            ["ffprobe", "-v", "error", "-show_entries", "format=duration",
             "-of", "default=nw=1:nk=1", src],
            capture_output=True, text=True, timeout=timeout,
        )
        if r.returncode != 0:
            return None
        val = float((r.stdout or "").strip())
        return val if val > 0 else None
    except Exception:
        return None


def read_tw_vid_data(index_html: str) -> list[dict]:
    m = TW_VID_DATA_RE.search(index_html)
    if not m:
        raise ValueError('TW_VID_DATA block <script id="tw-vid-data" type="application/json"> not found')
    data = json.loads(m.group(2) or "[]")
    if not isinstance(data, list):
        raise ValueError("TW_VID_DATA is not a JSON array")
    return data


def write_tw_vid_data(index_html: str, data: list[dict]) -> str:
    m = TW_VID_DATA_RE.search(index_html)
    if not m:
        raise ValueError('TW_VID_DATA block <script id="tw-vid-data" type="application/json"> not found')
    js = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    # Keep the inline <script> block safe even if a tweet contains "</script".
    js = js.replace("</", "<\\/")
    return index_html[: m.start()] + m.group(1) + js + m.group(3) + index_html[m.end():]


def update_total_chip(index_html: str, total: int) -> str:
    new_html, n = TWVID_TOTAL_RE.subn(lambda mm: f"{mm.group(1)}{total}{mm.group(2)}", index_html)
    if n != 1:
        raise ValueError(f"expected exactly 1 '전체 (N)' twvid chip, found {n}")
    return new_html


def sort_tw_vid_data(data: list[dict]) -> list[dict]:
    """Sort by (d, ts) descending; stable for ties."""
    return sorted(
        data,
        key=lambda x: (str(x.get("d", "")), str(x.get("ts", ""))),
        reverse=True,
    )


# ---------------------------------------------------------------------------
# Minimal Cloudflare R2 (S3, SigV4) client — stdlib only
# ---------------------------------------------------------------------------
def _r2_cfg() -> dict:
    return json.loads(R2_SECRETS.read_text())


def _sign(key: bytes, msg: str) -> bytes:
    return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).digest()


def _r2_sigv4(method: str, url: str, payload_hash: str, headers: dict) -> dict:
    cfg = _r2_cfg()
    u = urllib.parse.urlparse(url)
    now = dt.datetime.now(dt.timezone.utc)
    amz_date = now.strftime("%Y%m%dT%H%M%SZ")
    date_stamp = now.strftime("%Y%m%d")
    region = "auto"
    service = "s3"
    q = urllib.parse.parse_qsl(u.query, keep_blank_values=True)
    q.sort()
    canonical_qs = "&".join(
        f"{urllib.parse.quote(k, safe='-_.~')}={urllib.parse.quote(v, safe='-_.~')}" for k, v in q
    )
    canonical_uri = urllib.parse.quote(urllib.parse.unquote(u.path), safe="/-_.~")
    signed = {"host": u.netloc}
    for k, v in headers.items():
        if k.lower() == "host":
            continue
        signed[k.lower()] = v
    signed["x-amz-date"] = amz_date
    signed["x-amz-content-sha256"] = payload_hash
    header_names = sorted(signed.keys())
    canonical_headers = "".join(f"{k}:{signed[k].strip()}\n" for k in header_names)
    signed_headers = ";".join(header_names)
    canonical_request = "\n".join(
        [method, canonical_uri, canonical_qs, canonical_headers, signed_headers, payload_hash]
    )
    credential_scope = f"{date_stamp}/{region}/{service}/aws4_request"
    string_to_sign = "\n".join([
        "AWS4-HMAC-SHA256",
        amz_date,
        credential_scope,
        hashlib.sha256(canonical_request.encode("utf-8")).hexdigest(),
    ])
    k_date = _sign(("AWS4" + cfg["secret_access_key"]).encode(), date_stamp)
    k_region = _sign(k_date, region)
    k_service = _sign(k_region, service)
    k_signing = _sign(k_service, "aws4_request")
    signature = hmac.new(k_signing, string_to_sign.encode("utf-8"), hashlib.sha256).hexdigest()
    auth = (
        f"AWS4-HMAC-SHA256 Credential={cfg['access_key_id']}/{credential_scope}, "
        f"SignedHeaders={signed_headers}, Signature={signature}"
    )
    out = dict(headers)
    out["x-amz-date"] = amz_date
    out["x-amz-content-sha256"] = payload_hash
    out["Authorization"] = auth
    return out


def r2_put_file(key: str, path: Path, content_type: str, cache_control: str | None = None) -> tuple[int, str]:
    cfg = _r2_cfg()
    url = f"{cfg['endpoint']}/{cfg['bucket']}/{urllib.parse.quote(key, safe='/-_.~')}"
    size = path.stat().st_size
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    payload_hash = h.hexdigest()
    u = urllib.parse.urlparse(url)
    headers = {"Content-Type": content_type, "Content-Length": str(size)}
    if cache_control:
        headers["Cache-Control"] = cache_control
    signed = _r2_sigv4("PUT", url, payload_hash, headers)
    conn = http.client.HTTPSConnection(u.netloc, timeout=600)
    path_q = u.path + ("?" + u.query if u.query else "")
    conn.putrequest("PUT", path_q, skip_accept_encoding=True)
    for k, v in signed.items():
        conn.putheader(k, v)
    conn.endheaders()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            conn.send(chunk)
    resp = conn.getresponse()
    body = resp.read().decode("utf-8", errors="replace")
    conn.close()
    return resp.status, resp.getheader("ETag", "") or body[:200]


def verify_public(public_url: str, expect_size: int | None, content_type: str) -> bool:
    for attempt in range(3):
        try:
            sep = "&" if "?" in public_url else "?"
            req = urllib.request.Request(
                public_url + sep + "v=" + uuid.uuid4().hex[:8], method="HEAD",
                headers={"User-Agent": UA},
            )
            with urllib.request.urlopen(req, timeout=30) as r:
                cl = int(r.headers.get("Content-Length") or -1)
                ct = (r.headers.get("Content-Type") or "").lower()
                ok = ct.startswith(content_type)
                if expect_size is not None:
                    ok = ok and cl == expect_size
                if ok:
                    return True
        except Exception:
            pass
        time.sleep(1.5 * (attempt + 1))
    return False


# ---------------------------------------------------------------------------
# Video download / poster / transcode
# ---------------------------------------------------------------------------
def stream_download(url: str, dest: Path, timeout: int = 240, tries: int = 3) -> int:
    last: Exception | None = None
    for a in range(tries):
        try:
            tmp = dest.with_suffix(dest.suffix + ".part")
            req = urllib.request.Request(url, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=timeout) as r, open(tmp, "wb") as f:
                while True:
                    chunk = r.read(1024 * 1024)
                    if not chunk:
                        break
                    f.write(chunk)
            tmp.replace(dest)
            return dest.stat().st_size
        except Exception as e:
            last = e
            time.sleep(2 + a * 2)
    raise RuntimeError(f"download failed: {last}")


def make_poster(poster_url: str, dest: Path) -> None:
    """Download the video thumbnail and save it as a JPEG poster (<=1280px, q85)."""
    from PIL import Image

    url = (poster_url or "").replace("name=small&format=webp", "name=medium&format=jpg")
    if url and "format=" not in url:
        url += ("&" if "?" in url else "?") + "format=jpg"
    if not url:
        raise RuntimeError("missing poster url")
    _, _, data = http_get(url, tries=2, timeout=POSTER_TIMEOUT)
    im = Image.open(io.BytesIO(data))
    im.load()
    if im.mode != "RGB":
        im = im.convert("RGB")
    if max(im.size) > POSTER_MAX_EDGE:
        im.thumbnail((POSTER_MAX_EDGE, POSTER_MAX_EDGE), Image.LANCZOS)
    im.save(dest, "JPEG", quality=POSTER_QUALITY, optimize=True, progressive=True)


def ffprobe(path: Path) -> dict:
    r = subprocess.run(
        ["ffprobe", "-v", "error", "-show_streams", "-show_format", "-of", "json", str(path)],
        capture_output=True, text=True, timeout=60,
    )
    if r.returncode != 0:
        raise RuntimeError("ffprobe failed: " + (r.stderr or "").strip()[:200])
    return json.loads(r.stdout)


def has_audio(info: dict) -> bool:
    return any(s.get("codec_type") == "audio" for s in info.get("streams", []))


def faststart_ok(path: Path) -> bool:
    size = path.stat().st_size
    order = []
    with open(path, "rb") as f:
        pos = 0
        while pos + 8 <= size and len(order) < 8:
            f.seek(pos)
            hdr = f.read(8)
            if len(hdr) < 8:
                break
            n = int.from_bytes(hdr[:4], "big")
            typ = hdr[4:8].decode("latin-1")
            order.append(typ)
            if n == 1:
                n = int.from_bytes(f.read(8), "big")
            elif n == 0:
                break
            if n < 8:
                break
            pos += n
    if "moov" in order and "mdat" in order:
        return order.index("moov") < order.index("mdat")
    return False


def parse_fps(info: dict) -> float:
    v = next((s for s in info.get("streams", []) if s.get("codec_type") == "video"), None) or {}
    for key in ("avg_frame_rate", "r_frame_rate"):
        val = str(v.get(key) or "")
        if "/" in val:
            a, b = val.split("/", 1)
            try:
                if float(b) > 0 and float(a) > 0:
                    return float(a) / float(b)
            except Exception:
                pass
    return 30.0


def est_cpu_seconds(info: dict, dur: float) -> float:
    v = next((s for s in info.get("streams", []) if s.get("codec_type") == "video"), None) or {}
    w, h = int(v.get("width") or 0), int(v.get("height") or 0)
    return dur * (w * h * parse_fps(info)) / 71e6


def transcode(in_path: Path, out_path: Path, info: dict, crf: int, timeout_s: float) -> None:
    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
        "-i", str(in_path),
        "-map", "0:v:0", "-map", "0:a:0?", "-sn", "-dn", "-map_metadata", "-1",
        "-vf", SCALE_FILTER,
        "-c:v", "libx264", "-preset", "fast", "-crf", str(crf), "-pix_fmt", "yuv420p",
        "-threads", "2", "-filter_threads", "1",  # 4 threads on 4K60 was SIGKILLed (4GB RAM)
    ]
    cmd += ["-c:a", "aac", "-b:a", "128k"] if has_audio(info) else ["-an"]
    cmd += ["-movflags", "+faststart", str(out_path)]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
    if r.returncode != 0:
        raise RuntimeError(f"ffmpeg failed rc={r.returncode}: " + (r.stderr or "").strip()[-300:])


def transcode_segments(in_path: Path, out_path: Path, info: dict, nseg: int, crf: int,
                       work_dir: Path) -> None:
    """Per-process CPU limit (300 CPU-s) kills single 4K60 encodes; split and concat."""
    dur = float((info.get("format") or {}).get("duration") or 0)
    seg_dur = dur / nseg
    segs: list[Path] = []
    lines: list[str] = []
    try:
        for i in range(nseg):
            seg = work_dir / f"{out_path.stem}.seg{i}.mp4"
            segs.append(seg)
            cmd = [
                "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
                "-ss", f"{i * seg_dur:.3f}", "-t", f"{seg_dur:.3f}", "-i", str(in_path),
                "-map", "0:v:0", "-map", "0:a:0?", "-sn", "-dn", "-map_metadata", "-1",
                "-vf", SCALE_FILTER,
                "-c:v", "libx264", "-preset", "fast", "-crf", str(crf), "-pix_fmt", "yuv420p",
                "-threads", "2", "-filter_threads", "1",
            ]
            cmd += ["-c:a", "aac", "-b:a", "128k"] if has_audio(info) else ["-an"]
            cmd += ["-movflags", "+faststart", str(seg)]
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=240)
            if r.returncode != 0:
                raise RuntimeError(f"ffmpeg seg{i} failed rc={r.returncode}: " + (r.stderr or "").strip()[-200:])
            lines.append(f"file '{seg.name}'")
        lst = work_dir / f"{out_path.stem}.concat.txt"
        lst.write_text("\n".join(lines) + "\n")
        r = subprocess.run(
            ["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-f", "concat", "-safe", "0",
             "-i", str(lst), "-c", "copy", "-movflags", "+faststart", str(out_path)],
            capture_output=True, text=True, timeout=120,
        )
        if r.returncode != 0:
            raise RuntimeError(f"concat failed rc={r.returncode}: " + (r.stderr or "").strip()[-200:])
    finally:
        for s in segs:
            s.unlink(missing_ok=True)
        (work_dir / f"{out_path.stem}.concat.txt").unlink(missing_ok=True)


def verify_output(out_path: Path, in_dur: float) -> dict:
    oi = ffprobe(out_path)
    v = next((s for s in oi.get("streams", []) if s.get("codec_type") == "video"), None)
    if not v:
        raise RuntimeError("no video stream in output")
    w, h = int(v["width"]), int(v["height"])
    if v.get("codec_name") != "h264" or v.get("pix_fmt") != "yuv420p":
        raise RuntimeError(f"unexpected codec {v.get('codec_name')} {v.get('pix_fmt')}")
    if w % 2 or h % 2:
        raise RuntimeError(f"odd dims {w}x{h}")
    if min(w, h) > 1080:
        raise RuntimeError(f"short side >1080: {w}x{h}")
    out_dur = float((oi.get("format") or {}).get("duration") or 0)
    if in_dur > 0 and abs(out_dur - in_dur) > max(0.75, in_dur * 0.03):
        raise RuntimeError(f"duration mismatch in={in_dur:.2f} out={out_dur:.2f}")
    if not faststart_ok(out_path):
        raise RuntimeError("moov not before mdat (faststart missing)")
    return {"w": w, "h": h, "dur": round(out_dur, 3)}


def process_video(sid: str, idx: int, vinfo: dict, work_dir: Path) -> dict:
    """Download one own video, transcode <=1080p, upload mp4 + poster to R2."""
    key = f"{sid}_{idx}"
    in_path = work_dir / f"{key}.in.mp4"
    out_path = work_dir / f"{key}.out.mp4"
    jpg_path = work_dir / f"{key}.jpg"
    try:
        in_size = stream_download(vinfo["src"], in_path)
        info = ffprobe(in_path)
        v = next((s for s in info.get("streams", []) if s.get("codec_type") == "video"), None)
        if not v:
            raise RuntimeError("no video stream in input")
        in_dur = float((info.get("format") or {}).get("duration") or 0)
        if in_dur <= 0:
            raise RuntimeError("could not read video duration")
        if in_dur > MAX_DUR:
            return {"status": "skip_over95", "dur": round(in_dur, 2)}

        make_poster(vinfo.get("poster") or "", jpg_path)
        jpg_size = jpg_path.stat().st_size

        cpu_est = est_cpu_seconds(info, in_dur)
        nseg = max(2, min(6, int(-(-cpu_est // 150)))) if cpu_est > 200 else 0

        def encode(crf: int) -> None:
            out_path.unlink(missing_ok=True)
            if nseg:
                transcode_segments(in_path, out_path, info, nseg, crf, work_dir)
            else:
                transcode(in_path, out_path, info, crf, timeout_s=230.0)

        encode(24)
        meta = verify_output(out_path, in_dur)
        new_size = out_path.stat().st_size
        crf_used = 24
        if new_size >= in_size:
            encode(28)
            meta = verify_output(out_path, in_dur)
            new_size = out_path.stat().st_size
            crf_used = 28
            if new_size >= in_size:
                # Keep the original only when it already meets the output spec.
                try:
                    out_path.unlink(missing_ok=True)
                    shutil.copyfile(in_path, out_path)
                    meta = verify_output(out_path, in_dur)
                    crf_used = -1
                    new_size = out_path.stat().st_size
                except Exception:
                    encode(28)
                    meta = verify_output(out_path, in_dur)
                    new_size = out_path.stat().st_size
                    crf_used = 28

        mp4_key = f"{R2_VIDEO_PREFIX}/{key}.mp4"
        jpg_key = f"{R2_VIDEO_PREFIX}/{key}.jpg"
        st, _ = r2_put_file(mp4_key, out_path, "video/mp4", cache_control=R2_CACHE_CONTROL)
        if st != 200:
            raise RuntimeError(f"mp4 PUT status {st}")
        st2, _ = r2_put_file(jpg_key, jpg_path, "image/jpeg", cache_control=R2_CACHE_CONTROL)
        if st2 != 200:
            raise RuntimeError(f"jpg PUT status {st2}")
        ok1 = verify_public(PUBLIC_BASE + mp4_key, new_size, "video/mp4")
        ok2 = verify_public(PUBLIC_BASE + jpg_key, jpg_size, "image/jpeg")
        if not (ok1 and ok2):
            raise RuntimeError("public verify failed")
        return {
            "v": mp4_key,
            "p": jpg_key,
            "dur": round(meta["dur"], 1),
            "w": meta["w"],
            "h": meta["h"],
            "_crf": crf_used,
            "_size": new_size,
        }
    finally:
        for p in (in_path, out_path, jpg_path):
            try:
                p.unlink(missing_ok=True)
            except Exception:
                pass


# ---------------------------------------------------------------------------
# Sync planning
# ---------------------------------------------------------------------------
def fetch_timeline(profile_url: str, existing_ids: set[str], max_pages: int) -> list[dict]:
    """Fetch page 1 and, while still in unknown territory, up to max_pages total.

    Returns parsed raw items in page order (newest first).
    """
    url = profile_url
    all_items: list[dict] = []
    seen: set[str] = set()
    pages = 0
    while url and pages < max_pages:
        if pages:
            time.sleep(PAGE_DELAY)
        _, final_url, body = http_get(url)
        pages += 1
        page_html = body.decode("utf-8", errors="replace")
        items, more_href = parse_timeline(page_html)
        log(f"profile page {pages}: {len(items)} tweets parsed")
        for it in items:
            if it["id"] not in seen:
                seen.add(it["id"])
                all_items.append(it)
        if not items or not more_href or pages >= max_pages:
            break
        # Stop once this page contains a video tweet we already have in TW_VID_DATA.
        if any(it["id"] in existing_ids for it in items):
            break
        url = urllib.parse.urljoin(final_url or url, more_href)
    return all_items


def select_new_tweets(items: list[dict], existing_ids: set[str]):
    """Return candidates to check (newest first) and skip log lines."""
    candidates: list[dict] = []
    skipped: list[tuple[str, str]] = []
    seen: set[str] = set()
    for raw in items:
        sid = raw.get("id") or ""
        if not sid or sid in existing_ids or sid in seen:
            continue
        seen.add(sid)
        cand, reason = tweet_to_candidate(raw)
        if cand is None:
            skipped.append((sid, reason))
            continue
        candidates.append(cand)
    return candidates, skipped


def shortlist_videos(cand: dict) -> tuple[list[dict], list[dict]]:
    """Probe each own video's duration; split into <=95s videos and skipped ones.

    Videos whose duration could not be probed stay in the shortlist with
    dur=None (they are verified again after download).
    """
    short: list[dict] = []
    long_skips: list[dict] = []
    for idx, v in enumerate(cand["_videos"], start=1):
        dur = probe_duration(v["src"])
        item = {"idx": idx, "src": v["src"], "poster": v.get("poster") or "", "dur": dur}
        if dur is not None and dur > MAX_DUR:
            long_skips.append(item)
        else:
            short.append(item)
    return short, long_skips


def build_entry(cand: dict, videos: list[dict]) -> dict:
    return {
        "id": cand["id"],
        "d": cand["d"],
        "ts": cand["ts"],
        "t": cand["t"],
        "u": cand["u"],
        "rt": cand["rt"],
        "fav": cand["fav"],
        "videos": videos,
        "cat": cand["cat"],
    }


def fmt_dur(dur: float | None) -> str:
    return f"{dur:.1f}s" if dur is not None else "unknown"


def print_found(cand: dict, short: list[dict]) -> None:
    durs = ", ".join(fmt_dur(v["dur"]) for v in short)
    log(
        f"  + {cand['id']} | {cand['d']} | dur {durs} | tag {cand['cat'] or '\"\"'} "
        f"| {cand['t'] or '(no text)'} | {len(short)} video(s) | RT {cand['rt']} · ♥ {cand['fav']}"
    )


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Sync new @glitterMH short video tweets from xitter.cf into index.html"
    )
    ap.add_argument("--index", default=str(DEFAULT_INDEX), help="path to index.html")
    ap.add_argument("--check", action="store_true",
                    help="exit 0 if >=1 new short video tweet, exit 1 if nothing new (no writes)")
    ap.add_argument("--dry-run", action="store_true",
                    help="report new short video tweets without downloading or writing")
    ap.add_argument("--max-pages", type=int, default=DEFAULT_MAX_PAGES,
                    help="max profile pages to read (default 2)")
    ap.add_argument("--profile-url", default=PROFILE_URL,
                    help="timeline URL (default https://xitter.cf/glitterMH)")
    ap.add_argument("--work-dir", default=None,
                    help="temp folder for downloads (default: a fresh folder under /workspace/.tmp)")
    ap.add_argument("--budget-seconds", type=float, default=0.0,
                    help="stop starting new videos after this many seconds in sync mode (0 = no limit)")
    args = ap.parse_args(argv)

    index_path = Path(args.index)

    try:
        index_html = index_path.read_text(encoding="utf-8")
        data = read_tw_vid_data(index_html)
    except Exception as e:
        log(f"ERROR: cannot read TW_VID_DATA from {index_path}: {e}")
        return 2
    existing_ids = {str(x.get("id")) for x in data if isinstance(x, dict)}
    total_videos = sum(len(x.get("videos") or []) for x in data if isinstance(x, dict))
    log(f"index.html: {len(data)} video tweets / {total_videos} videos already listed")

    try:
        items = fetch_timeline(args.profile_url, existing_ids, max(1, args.max_pages))
    except Exception as e:
        log(f"ERROR: could not fetch timeline {args.profile_url}: {e}")
        return 2

    if not items:
        log("WARN: timeline returned no tweets (site layout change?); nothing changed")
        return 2

    candidates, skipped = select_new_tweets(items, existing_ids)
    for sid, reason in skipped:
        log(f"  skip {sid}: {reason}")

    found: list[tuple[dict, list[dict]]] = []
    for cand in candidates:
        short, long_skips = shortlist_videos(cand)
        for ls in long_skips:
            log(f"  skip {cand['id']}: video over {MAX_DUR:.0f}s ({ls['dur']:.1f}s)")
        if not short:
            continue
        found.append((cand, short))
        if args.check or args.dry_run:
            print_found(cand, short)

    if not found:
        log("no new short video tweets; index.html left untouched")
        return 1 if args.check else 0

    log(f"new short video tweets: {len(found)}")

    if args.check:
        log(f"check: {len(found)} new short video tweet(s) found; index.html not modified")
        return 0

    if args.dry_run:
        log(f"dry-run: would add {len(found)} tweet(s); index.html not written")
        return 0

    # ---- sync mode: download / transcode / upload / patch index.html ----
    if args.work_dir:
        work_dir = Path(args.work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)
        cleanup_dir = False
    else:
        base = Path("/workspace/.tmp")
        base.mkdir(parents=True, exist_ok=True) if base.parent.exists() else None
        work_dir = Path(tempfile.mkdtemp(prefix="glitter-twvid-", dir=str(base) if base.is_dir() else None))
        cleanup_dir = True

    added: list[dict] = []
    failures = 0
    pending = 0
    t0 = time.time()
    try:
        for ci, (cand, short) in enumerate(found):
            if args.budget_seconds and (time.time() - t0) > args.budget_seconds:
                pending = len(found) - ci
                log(f"budget reached ({args.budget_seconds:.0f}s); {pending} tweet(s) left for the next run")
                break
            video_items: list[dict] = []
            failed = False
            for sv in short:
                try:
                    rec = process_video(cand["id"], sv["idx"], sv, work_dir)
                except Exception as e:
                    log(f"  ERROR {cand['id']}_{sv['idx']}: {repr(e)[:300]}")
                    failed = True
                    break
                if rec.get("status") == "skip_over95":
                    log(f"  skip {cand['id']}: video over {MAX_DUR:.0f}s ({rec['dur']:.1f}s, after download)")
                    continue
                video_items.append({
                    "v": rec["v"], "p": rec["p"], "dur": rec["dur"], "w": rec["w"], "h": rec["h"],
                })
                log(
                    f"  ok {cand['id']}_{sv['idx']}: {rec['w']}x{rec['h']} dur={rec['dur']} "
                    f"size={rec['_size']} crf={rec['_crf']}"
                )
            if failed:
                failures += 1
                continue
            if not video_items:
                continue
            added.append(build_entry(cand, video_items))
    finally:
        if cleanup_dir:
            shutil.rmtree(work_dir, ignore_errors=True)

    if not added:
        if pending:
            log(f"pending {pending} tweet(s); index.html left untouched (will retry next run)")
            return 0
        log("ERROR: new short video tweets found but none could be added; index.html left untouched")
        return 2

    merged = sort_tw_vid_data(data + added)
    new_html = write_tw_vid_data(index_html, merged)
    new_html = update_total_chip(new_html, len(merged))
    if new_html != index_html:
        tmp = index_path.with_name(index_path.name + ".part")
        tmp.write_text(new_html, encoding="utf-8")
        tmp.replace(index_path)
        log(
            f"wrote {index_path} (total video tweets: {len(merged)}, videos: "
            f"{sum(len(x.get('videos') or []) for x in merged)}); summary: added {len(added)} tweet(s)"
        )
    else:
        log("no change after patching; index.html left untouched")

    if failures or pending:
        log(f"WARN: {failures} failure(s), {pending} pending; the rest will be retried next run")
        return 2 if failures else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
