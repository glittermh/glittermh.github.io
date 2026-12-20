#!/usr/bin/env python3
"""Sync new @puppykmh media tweets from xitter.cf into 강바 (/puppykmh/).

Companion to sync_twitter.py for the 🌐 https://glittermh.com/puppykmh/ page.
Standard library + Pillow + ffmpeg/ffprobe (only needed when media is actually
downloaded and processed).

Source
  https://xitter.cf/puppykmh  (Nitter-style HTML). Page 1 lists the latest ~20
  tweets (plus a pinned tweet when present); the "Load more" link carries a
  `cursor`. The script reads page 1 and keeps following the cursor only while
  it has not yet reached a non-pinned tweet that is already in #tw-data
  (capped at --max-pages, default 3).

Selection rules (settled with the user)
  * Tweet id must not already be in index.html's #tw-data.
  * Tweet id must not be in scripts/puppykmh_skip_ids.json (tweets the user
    permanently removed from 강바 on 2026-12-20) — never re-add them.
  * The tweet must have its OWN photo(s) or video(s) uploaded by @puppykmh.
    Media that belongs only to a quoted tweet is ignored: text-only tweets
    and quote-only tweets are skipped.
  * For quote tweets that also carry @puppykmh's own photos/videos, only the
    own uploads are kept (the quoted tweet's media is never parsed).
  * Retweets / items whose author class is not author-puppykmh are skipped.

What a new tweet becomes
  * Photos: downloaded with `?name=orig`, EXIF-rotated, colour-managed to sRGB,
    shrunk to a long edge of at most 1600px and saved as JPEG q87 at
    tw-photos/{status_id}_{idx}.jpg (idx starts at 1).
  * Videos <= 90s: downloaded, transcoded to H.264/yuv420p <= 1080p +faststart
    (CRF 27, AAC 128k when audio exists), poster saved as JPEG q85 (<=1280px),
    uploaded to Cloudflare R2 at puppykmh-videos/{status_id}_{idx}.mp4 and
    puppykmh-videos/{status_id}_{idx}.jpg using /workspace/.secrets/r2.json.
    Entry v item: {"v": "puppykmh-videos/{id}_{idx}.mp4",
                   "p": "puppykmh-videos/{id}_{idx}.jpg",
                   "dur": <seconds>, "w": <out w>, "h": <out h>}
  * Videos > 90s: not uploaded; poster saved to thumbs/{status_id}_{idx}.jpg and
    the card opens the original tweet.
    Entry v item: {"e": 1, "p": "thumbs/{id}_{idx}.jpg", "dur": <seconds>}
  * An entry {"id","c","d","t","ts","u","m","rt","fav"[,"v"]} is added to the
    <script id="tw-data" type="application/json"> array in index.html:
      c   auto category: 🎞 · 💖 · 🐶 · 🗑 (user can adjust via ?admin=1)
      d   tweet date in KST, YYYYMMDD
      t   tweet text with whitespace collapsed to single spaces
      ts  tweet time in KST, YYYY-MM-DDTHH:MM:SS
      u   https://x.com/puppykmh/status/{id}
      m   ["tw-photos/{id}_1.jpg", ...]  (empty list when the tweet has no photo)
      rt / fav  retweet / like counts from the timeline's tweet-stats row
    The array is kept sorted by (d, ts) descending (new tweets are prepended).
    The static fallback category chip counts in the Twitter tab are refreshed
    from the merged data. index.html is only rewritten when something changed.

Modes / exit codes
  default      add new tweets (download/upload media + update index.html);
               exit 0, or 2 when the timeline could not be fetched/parsed or
               a candidate's media failed (it will be retried next run).
  --dry-run    report what would be added; never writes; exit 0 (2 on error).
  --check      report new tweets; never writes. exit 0 if >=1 new tweet is
               found, exit 1 if there is nothing new (unchanged), exit 2 on
               a fetch/parse error.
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
PROFILE_URL = "https://xitter.cf/puppykmh"
USERNAME = "puppykmh"
STATUS_URL = f"https://x.com/{USERNAME}/status/{{sid}}"
DEFAULT_MAX_PAGES = 3
PAGE_DELAY = 1.5        # seconds between paginated requests
PHOTO_DELAY = 0.4       # seconds between photo downloads

SITE_ROOT = Path(__file__).resolve().parent.parent
PUPPY_ROOT = SITE_ROOT / "puppykmh"
DEFAULT_INDEX = PUPPY_ROOT / "index.html"
DEFAULT_SKIP_IDS = Path(__file__).resolve().parent / "puppykmh_skip_ids.json"
PHOTO_URL_PREFIX = "tw-photos"
THUMB_URL_PREFIX = "thumbs"
R2_VIDEO_PREFIX = "puppykmh-videos"
PUBLIC_BASE = "https://pub-4124d245d79b455bb1aae1919f545545.r2.dev/"
R2_SECRETS = Path(os.environ.get("PUPPYKMH_R2_SECRETS", "/workspace/.secrets/r2.json"))
R2_CACHE_CONTROL = "public, max-age=31536000"

MAX_EDGE = 1600
JPEG_QUALITY = 87
POSTER_MAX_EDGE = 1280
POSTER_QUALITY = 85
MAX_VIDEO_SECONDS = 90.0

KST = dt.timezone(dt.timedelta(hours=9))
# UTC timestamp -> KST offset (timeline date_title is UTC)
KST_SHIFT = dt.timedelta(hours=9)

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
)
BASE_HEADERS = {
    "User-Agent": UA,
    "Accept-Language": "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7",
}

TW_DATA_RE = re.compile(
    r'(<script id="tw-data" type="application/json">)(.*?)(</script>)', re.S
)
TW_CHIP_RE = re.compile(
    r'(<button class="chip[^"]*" data-twcat="([^"]+)"[^>]*><span class="cat-ico">[^<]*</span> <span>\()(\d+)(\)</span></button>)'
)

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
# Category auto-classification (matches the 4 emoji categories in 강바)
#   🎞 폰카   💖 후기   🐶 컷   🗑 기타 (user reviews/moves anytime via ?admin=1)
# ---------------------------------------------------------------------------
MINHEE_RE = re.compile(
    r"민희|강민희|강미니|미니|강쥐즈|겨울즈|뀨|모짱|크래비티|러비티", re.IGNORECASE
)
REVIEW_RE = re.compile(
    r"후기|팬싸|영통|생일카페|생카|굿즈|시즌그리팅|우치와|슬로건|포토북|브이로그|vlog|다녀왔|만났",
    re.IGNORECASE,
)
FOOD_DAILY_RE = re.compile(
    r"먹|맛|배고|라면|떡볶이|치킨|피자|케이크|커피|카페|빵|술|맥주|소주|고기|회식|야구|웹툰|"
    r"친구|카톡|택배|쇼핑|쿠폰|금액권|날씨|배달|요리|음식|디저트|초밥|스시|분식|떡|과자|아이스크림",
    re.IGNORECASE,
)


def log(msg: str) -> None:
    print(msg, flush=True)


def classify_tweet(text: str, has_video: bool, has_photo: bool) -> tuple[str, str]:
    """Return (emoji category, reason). Defaults to 🎞 for video, 🐶 for photo."""
    t = text or ""
    if REVIEW_RE.search(t):
        return "💖", "후기/팬싸/생카 keyword"
    if FOOD_DAILY_RE.search(t) and not MINHEE_RE.search(t):
        return "🗑", "non-Minhee food/daily keyword"
    if MINHEE_RE.search(t):
        return ("🎞" if has_video else "🐶"), "Minhee mention"
    return ("🎞" if has_video else "🐶"), ("default video" if has_video else "default photo")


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


def http_head(url: str, timeout: int = 30):
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.status, dict(resp.headers)


# ---------------------------------------------------------------------------
# Timeline HTML parser (stdlib only) — own media only, quote subtree ignored
# ---------------------------------------------------------------------------
class _TimelineParser(HTMLParser):
    """Extract timeline items and the 'Load more' link from xitter HTML.

    Each item: {"id", "date_title", "content", "photos", "videos", "pinned",
                "has_quote", "rt", "fav", "author"}.
    Anything inside <div class="quote ..."> is ignored, so only @puppykmh's
    own photos/videos are collected.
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
                    "photos": [],
                    "videos": [],
                    "pinned": False,
                    "has_quote": False,
                    "rt": 0,
                    "fav": 0,
                    "author": "",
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
            if tag == "a" and "still-image" in classes:
                href = d.get("href") or ""
                if "pbs.twimg.com/media/" in href and href not in self._item["photos"]:
                    self._item["photos"].append(href)
            elif tag == "video":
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


def normalize_photo_url(url: str) -> str:
    """Force `?name=orig` on a pbs.twimg.com media URL."""
    base = url.split("?", 1)[0].split("#", 1)[0]
    return base + "?name=orig"


def normalize_poster_url(url: str) -> str:
    """Force `?name=orig` on a pbs.twimg.com poster URL (fallback: raw)."""
    if not url:
        return ""
    base = url.split("?", 1)[0].split("#", 1)[0]
    return base + "?name=orig" if base else url


def tweet_to_candidate(raw: dict, now_utc: dt.datetime | None = None) -> tuple[dict | None, str]:
    """Apply the own-media rules to one parsed timeline item.

    Returns (candidate, reason). `candidate` is None when the tweet is skipped;
    `reason` is a short explanation for logs.
    """
    sid = raw.get("id") or ""
    if not sid:
        return None, "missing id"
    author = (raw.get("author") or "").strip()
    if author and author.lower() != USERNAME:
        return None, f"not @{USERNAME} (author {author})"

    content = raw.get("content") or ""
    photos = []
    for u in (raw.get("photos") or []):
        if "pbs.twimg.com/media/" not in u:
            continue
        nu = normalize_photo_url(u)
        if nu not in photos:
            photos.append(nu)
    videos = []
    seen_src: set[str] = set()
    for v in (raw.get("videos") or []):
        src = (v.get("src") or "").strip()
        if not src or src in seen_src:
            continue
        seen_src.add(src)
        videos.append({"src": src, "poster": v.get("poster") or ""})

    if not photos and not videos:
        if raw.get("has_quote"):
            return None, "quote only (no own media)"
        return None, "text only (no own media)"

    release = parse_tweet_datetime(raw.get("date_title") or "")
    if release is None:
        release = now_utc or dt.datetime.now(dt.timezone.utc).replace(tzinfo=None)
    kst = release + KST_SHIFT
    d = kst.strftime("%Y%m%d")
    ts = kst.strftime("%Y-%m-%dT%H:%M:%S")
    text = re.sub(r"\s+", " ", content).strip()
    cat, cat_reason = classify_tweet(text, has_video=bool(videos), has_photo=bool(photos))

    cand = {
        "id": sid,
        "c": cat,
        "d": d,
        "t": text,
        "ts": ts,
        "u": STATUS_URL.format(sid=sid),
        "rt": int(raw.get("rt") or 0),
        "fav": int(raw.get("fav") or 0),
        "_photos": photos,
        "_videos": videos,
        "_has_quote": bool(raw.get("has_quote")),
        "_cat_reason": cat_reason,
    }
    return cand, "ok"


# ---------------------------------------------------------------------------
# index.html TW_DATA read / write (+ static category chip counts)
# ---------------------------------------------------------------------------
def read_tw_data(index_html: str) -> list[dict]:
    m = TW_DATA_RE.search(index_html)
    if not m:
        raise ValueError('TW_DATA block <script id="tw-data" type="application/json"> not found')
    data = json.loads(m.group(2) or "[]")
    if not isinstance(data, list):
        raise ValueError("TW_DATA is not a JSON array")
    return data


def write_tw_data(index_html: str, data: list[dict]) -> str:
    m = TW_DATA_RE.search(index_html)
    if not m:
        raise ValueError('TW_DATA block <script id="tw-data" type="application/json"> not found')
    js = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    # Keep the inline <script> block safe even if a tweet contains "</script".
    js = js.replace("</", "<\\/")
    return index_html[: m.start()] + m.group(1) + js + m.group(3) + index_html[m.end():]


def update_category_chip_counts(index_html: str, data: list[dict]) -> str:
    """Refresh the static fallback counts in the Twitter category chips."""
    counts: dict[str, int] = {}
    for tw in data:
        if not isinstance(tw, dict) or tw.get("isDeleted"):
            continue
        c = tw.get("c")
        if c:
            counts[c] = counts.get(c, 0) + 1

    def repl(m: re.Match) -> str:
        cat = m.group(2)
        if cat not in counts:
            return m.group(0)
        return m.group(1) + str(counts[cat]) + m.group(4)

    return TW_CHIP_RE.sub(repl, index_html)


def sort_tw_data(data: list[dict]) -> list[dict]:
    """Sort by (d, ts) descending; stable for ties."""
    return sorted(
        data,
        key=lambda x: (str(x.get("d", "")), str(x.get("ts", ""))),
        reverse=True,
    )


# ---------------------------------------------------------------------------
# Photo download / conversion
# ---------------------------------------------------------------------------
def _to_srgb_rgb(im):
    """Convert any Pillow image to 8-bit RGB in sRGB (ICC-aware when possible)."""
    from PIL import Image, ImageCms

    icc = None
    try:
        icc = im.info.get("icc_profile")
    except Exception:
        icc = None
    if im.mode in ("RGBA", "LA", "P"):
        rgba = im.convert("RGBA")
        bg = Image.new("RGB", rgba.size, (255, 255, 255))
        bg.paste(rgba, mask=rgba.getchannel("A"))
        rgb = bg
    elif im.mode != "RGB":
        rgb = im.convert("RGB")
    else:
        rgb = im
    if icc:
        try:
            src_profile = ImageCms.ImageCmsProfile(io.BytesIO(icc))
            dst_profile = ImageCms.createProfile("sRGB")
            return ImageCms.profileToProfile(rgb, src_profile, dst_profile, outputMode="RGB")
        except Exception:
            pass
    return rgb


def convert_and_save(data: bytes, dest: Path) -> None:
    """Decode image bytes, honour EXIF rotation, fit 1600px, save JPEG q87."""
    from PIL import Image, ImageOps

    im = Image.open(io.BytesIO(data))
    im.load()
    im = ImageOps.exif_transpose(im)
    im = _to_srgb_rgb(im)
    if max(im.size) > MAX_EDGE:
        im.thumbnail((MAX_EDGE, MAX_EDGE), Image.LANCZOS)
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_name(dest.name + ".part")
    im.save(tmp, "JPEG", quality=JPEG_QUALITY, optimize=True, progressive=True)
    tmp.replace(dest)


def save_poster(data: bytes, dest: Path, max_edge: int = POSTER_MAX_EDGE) -> tuple[int, int]:
    """Save a video poster as sRGB JPEG q85, long edge <= max_edge."""
    from PIL import Image, ImageOps

    im = Image.open(io.BytesIO(data))
    im.load()
    im = ImageOps.exif_transpose(im)
    rgb = _to_srgb_rgb(im)
    if max(rgb.size) > max_edge:
        rgb.thumbnail((max_edge, max_edge), Image.LANCZOS)
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_name(dest.name + ".part")
    rgb.save(tmp, "JPEG", quality=POSTER_QUALITY, optimize=True, progressive=True)
    tmp.replace(dest)
    return rgb.size


def download_photos(cand: dict, photos_dir: Path, photo_delay: float = PHOTO_DELAY) -> list[str] | None:
    """Download every own photo of a candidate tweet. Returns the m-list or None."""
    sid = cand["id"]
    saved: list[str] = []
    for idx, url in enumerate(cand["_photos"], 1):
        dest = photos_dir / f"{sid}_{idx}.jpg"
        rel = f"{PHOTO_URL_PREFIX}/{sid}_{idx}.jpg"
        if dest.exists() and dest.stat().st_size > 1000:
            saved.append(rel)
            continue
        ok = False
        last_err: Exception | None = None
        for attempt in range(1, 5):
            try:
                _, _, body = http_get(url, tries=1, timeout=45)
                convert_and_save(body, dest)
                ok = True
                break
            except Exception as e:
                last_err = e
                wait = 2 + attempt * 2
                log(f"  photo retry {sid}_{idx} ({attempt}/4): {last_err}")
                time.sleep(wait)
        if not ok:
            log(f"  WARN photo download failed for {sid}_{idx}: {last_err}")
            return None
        saved.append(rel)
        if photo_delay:
            time.sleep(photo_delay)
    return saved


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
                public_url + sep + "v=" + uuid.uuid4().hex[:8], method="HEAD", headers={"User-Agent": UA}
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
# Video download / transcode / upload
# ---------------------------------------------------------------------------
SCALE_FILTER = "scale='if(gt(iw,ih),-2,min(1080,iw))':'if(gt(iw,ih),min(1080,ih),-2)'"
CRF = "27"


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
                big = f.read(8)
                n = int.from_bytes(big, "big")
            elif n == 0:
                break
            if n < 8:
                break
            pos += n
    if "moov" in order and "mdat" in order:
        return order.index("moov") < order.index("mdat")
    return False


def stream_download(url: str, dest: Path, timeout: int = 180, tries: int = 4) -> int:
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
            time.sleep(1.5 + a * 2)
    raise RuntimeError(f"download failed: {last}")


def fetch_poster_bytes(poster_url: str) -> bytes:
    urls = []
    orig = normalize_poster_url(poster_url)
    if orig:
        urls.append(orig)
    if poster_url and poster_url not in urls:
        urls.append(poster_url)
    last: Exception | None = None
    for u in urls:
        try:
            _, _, body = http_get(u, tries=2, timeout=45)
            return body
        except Exception as e:
            last = e
    raise RuntimeError(f"poster fetch failed: {last}")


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


def enc_cmd(in_path: Path, out_path: Path, info: dict, crf: str = CRF) -> list[str]:
    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
        "-i", str(in_path),
        "-map", "0:v:0", "-map", "0:a:0?", "-sn", "-dn", "-map_metadata", "-1",
        "-vf", SCALE_FILTER,
        "-c:v", "libx264", "-preset", "fast", "-crf", crf, "-pix_fmt", "yuv420p",
    ]
    if has_audio(info):
        cmd += ["-c:a", "aac", "-b:a", "128k"]
    else:
        cmd += ["-an"]
    cmd += ["-movflags", "+faststart", str(out_path)]
    return cmd


def transcode_segmented(in_path: Path, out_path: Path, in_info: dict, dur: float, nseg: int, work_dir: Path) -> None:
    seg_dur = dur / nseg
    list_lines = []
    seg_paths = []
    try:
        for i in range(nseg):
            seg_path = work_dir / f"{out_path.stem}.seg{i}.mp4"
            seg_paths.append(seg_path)
            ss = i * seg_dur
            cmd = [
                "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
                "-ss", f"{ss:.3f}", "-t", f"{seg_dur:.3f}", "-i", str(in_path),
                "-map", "0:v:0", "-map", "0:a:0?", "-sn", "-dn", "-map_metadata", "-1",
                "-vf", SCALE_FILTER,
                "-c:v", "libx264", "-preset", "fast", "-crf", CRF, "-pix_fmt", "yuv420p",
            ]
            if has_audio(in_info):
                cmd += ["-c:a", "aac", "-b:a", "128k"]
            else:
                cmd += ["-an"]
            cmd += ["-movflags", "+faststart", str(seg_path)]
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=280)
            if r.returncode != 0:
                raise RuntimeError(f"ffmpeg seg{i} failed rc={r.returncode}: " + (r.stderr or "").strip()[-200:])
            list_lines.append(f"file '{seg_path.name}'")
        list_path = work_dir / f"{out_path.stem}.concat.txt"
        list_path.write_text("\n".join(list_lines) + "\n")
        cmd = [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
            "-f", "concat", "-safe", "0", "-i", str(list_path),
            "-c", "copy", "-movflags", "+faststart", str(out_path),
        ]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
        if r.returncode != 0:
            raise RuntimeError(f"concat failed rc={r.returncode}: " + (r.stderr or "").strip()[-200:])
    finally:
        for p in seg_paths:
            p.unlink(missing_ok=True)


def verify_output(out_path: Path, in_dur: float) -> dict:
    out_info = ffprobe(out_path)
    v = next((s for s in out_info.get("streams", []) if s.get("codec_type") == "video"), None)
    if not v:
        raise RuntimeError("no video stream in output")
    w, h = int(v["width"]), int(v["height"])
    if v.get("codec_name") != "h264" or v.get("pix_fmt") != "yuv420p":
        raise RuntimeError(f"unexpected codec {v.get('codec_name')} {v.get('pix_fmt')}")
    if w % 2 or h % 2:
        raise RuntimeError(f"odd dims {w}x{h}")
    if min(w, h) > 1080:
        raise RuntimeError(f"short side >1080: {w}x{h}")
    out_dur = float((out_info.get("format") or {}).get("duration") or 0)
    if in_dur > 0 and abs(out_dur - in_dur) > max(0.75, in_dur * 0.03):
        raise RuntimeError(f"duration mismatch in={in_dur:.2f} out={out_dur:.2f}")
    if not faststart_ok(out_path):
        raise RuntimeError("moov not before mdat (faststart missing)")
    return {"w": w, "h": h, "dur": round(out_dur, 3)}


def process_video(sid: str, idx: int, vinfo: dict, thumbs_dir: Path, work_dir: Path) -> dict:
    """Download one video and either upload (<=90s) to R2 or keep a poster (>90s)."""
    key = f"{sid}_{idx}"
    in_path = work_dir / f"{key}.in.mp4"
    out_path = work_dir / f"{key}.out.mp4"
    jpg_path = work_dir / f"{key}.jpg"
    try:
        stream_download(vinfo["src"], in_path)
        info = ffprobe(in_path)
        v = next((s for s in info.get("streams", []) if s.get("codec_type") == "video"), None)
        if not v:
            raise RuntimeError("no video stream in input")
        in_dur = float((info.get("format") or {}).get("duration") or 0)
        if in_dur <= 0:
            raise RuntimeError("could not read video duration")

        if in_dur > MAX_VIDEO_SECONDS:
            # Over 90s: keep only the poster + original tweet link.
            dest = thumbs_dir / f"{key}.jpg"
            pdata = fetch_poster_bytes(vinfo.get("poster") or "")
            save_poster(pdata, dest)
            return {"e": 1, "p": f"{THUMB_URL_PREFIX}/{key}.jpg", "dur": round(in_dur, 1)}

        # <= 90s: poster + transcode + R2 upload
        pdata = fetch_poster_bytes(vinfo.get("poster") or "")
        save_poster(pdata, jpg_path)

        cpu_est = est_cpu_seconds(info, in_dur)
        if cpu_est > 200:
            nseg = max(2, min(6, int(-(-cpu_est // 150))))
            transcode_segmented(in_path, out_path, info, in_dur, nseg, work_dir)
        else:
            r = subprocess.run(enc_cmd(in_path, out_path, info), capture_output=True, text=True, timeout=280)
            if r.returncode != 0:
                raise RuntimeError(f"ffmpeg failed rc={r.returncode}: " + (r.stderr or "").strip()[-300:])
        meta = verify_output(out_path, in_dur)
        new_size = out_path.stat().st_size

        v_key = f"{R2_VIDEO_PREFIX}/{key}.mp4"
        p_key = f"{R2_VIDEO_PREFIX}/{key}.jpg"
        st, etag = r2_put_file(v_key, out_path, "video/mp4", cache_control=R2_CACHE_CONTROL)
        if st != 200:
            raise RuntimeError(f"mp4 PUT {st}: {etag}")
        st2, etag2 = r2_put_file(p_key, jpg_path, "image/jpeg", cache_control=R2_CACHE_CONTROL)
        if st2 != 200:
            raise RuntimeError(f"jpg PUT {st2}: {etag2}")
        if not verify_public(PUBLIC_BASE + p_key, jpg_path.stat().st_size, "image/jpeg"):
            raise RuntimeError("public poster verify failed")
        if not verify_public(PUBLIC_BASE + v_key, new_size, "video/mp4"):
            raise RuntimeError("public mp4 verify failed")
        return {
            "v": v_key,
            "p": p_key,
            "dur": round(in_dur, 1),
            "w": meta["w"],
            "h": meta["h"],
        }
    finally:
        for p in (in_path, out_path, jpg_path):
            p.unlink(missing_ok=True)


def process_videos(cand: dict, thumbs_dir: Path, work_dir: Path) -> list[dict] | None:
    sid = cand["id"]
    out: list[dict] = []
    for idx, vinfo in enumerate(cand["_videos"], 1):
        try:
            out.append(process_video(sid, idx, vinfo, thumbs_dir, work_dir))
        except Exception as e:
            log(f"  WARN video failed for {sid}_{idx}: {e}")
            return None
        time.sleep(0.3)
    return out


# ---------------------------------------------------------------------------
# Sync planning
# ---------------------------------------------------------------------------
def load_skip_ids(path: Path) -> set[str]:
    ids: set[str] = set()
    if path.exists():
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                raw = raw.get("deleted") or raw.get("ids") or []
            if isinstance(raw, list):
                ids.update(str(x) for x in raw if str(x).isdigit())
        except Exception as e:
            log(f"WARN could not read skip ids {path}: {e}")
    try:
        req = urllib.request.Request(
            "https://glitter-likes.glittermh.workers.dev/puppy/overrides",
            headers={"User-Agent": "puppykmh-sync/1.0"},
        )
        with urllib.request.urlopen(req, timeout=8) as resp:
            ov = json.loads(resp.read().decode("utf-8"))
            if isinstance(ov, dict) and isinstance(ov.get("del"), list):
                ids.update(str(x) for x in ov["del"] if str(x).isdigit())
    except Exception as e:
        log(f"WARN could not fetch remote puppy overrides: {e}")
    return ids


def fetch_timeline(profile_url: str, existing_ids: set[str], max_pages: int) -> list[dict]:
    """Fetch page 1 and follow cursors until a known non-pinned tweet is met.

    Returns parsed raw items in page order (newest first, pinned first).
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
        if not items:
            break
        # Stop as soon as this page reaches a tweet we already have (pinned
        # tweets are skipped for this check because they sit on every page).
        if any((not it.get("pinned")) and it["id"] in existing_ids for it in items):
            break
        if not more_href or "cursor=" not in more_href:
            break
        url = urllib.parse.urljoin(final_url or url, more_href)
    return all_items


def select_new_tweets(
    items: list[dict], existing_ids: set[str], skip_ids: set[str], now_utc: dt.datetime | None = None
):
    """Return candidates to add (page order: newest first) and skip log lines."""
    candidates: list[dict] = []
    skipped: list[tuple[str, str]] = []
    seen: set[str] = set()
    for raw in items:
        sid = raw.get("id") or ""
        if not sid or sid in existing_ids or sid in seen:
            continue
        seen.add(sid)
        if sid in skip_ids:
            skipped.append((sid, "deleted by user (skip list)"))
            continue
        cand, reason = tweet_to_candidate(raw, now_utc)
        if cand is None:
            skipped.append((sid, reason))
            continue
        candidates.append(cand)
    return candidates, skipped


def public_entry(cand: dict, photos: list[str], videos: list[dict]) -> dict:
    entry = {
        "id": cand["id"],
        "c": cand["c"],
        "d": cand["d"],
        "t": cand["t"],
        "ts": cand["ts"],
        "u": cand["u"],
        "m": photos,
        "rt": cand.get("rt", 0),
        "fav": cand.get("fav", 0),
    }
    if videos:
        entry["v"] = videos
    return entry


def print_candidates(candidates: list[dict]) -> None:
    for c in candidates:
        note = " [quote: own media only]" if c.get("_has_quote") else ""
        media_bits = []
        if c["_photos"]:
            media_bits.append(f"photo {len(c['_photos'])}")
        if c["_videos"]:
            media_bits.append(f"video {len(c['_videos'])}")
        log(
            f"  + {c['id']} | {c['d']} {c['ts'][11:]} | c={c['c']} ({c['_cat_reason']}) "
            f"| {c['t'] or '(no text)'} | {', '.join(media_bits)} "
            f"| RT {c.get('rt', 0)} ♥ {c.get('fav', 0)}{note}"
        )


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Sync new @puppykmh media tweets from xitter.cf into 강바 (puppykmh/index.html)"
    )
    ap.add_argument("--index", default=str(DEFAULT_INDEX), help="path to puppykmh/index.html")
    ap.add_argument("--photos-dir", default=None,
                    help="destination folder for photos (default: <index dir>/tw-photos)")
    ap.add_argument("--thumbs-dir", default=None,
                    help="destination folder for >90s video posters (default: <index dir>/thumbs)")
    ap.add_argument("--skip-ids", default=str(DEFAULT_SKIP_IDS),
                    help="JSON file with permanently deleted tweet ids to never re-add")
    ap.add_argument("--check", action="store_true",
                    help="exit 0 if >=1 new tweet, exit 1 if nothing new (no writes)")
    ap.add_argument("--dry-run", action="store_true",
                    help="report new tweets without downloading or writing")
    ap.add_argument("--max-pages", type=int, default=DEFAULT_MAX_PAGES,
                    help="max profile pages to read (default 3)")
    ap.add_argument("--profile-url", default=PROFILE_URL,
                    help="timeline URL (default https://xitter.cf/puppykmh)")
    ap.add_argument("--now", default=None,
                    help="override current UTC time (ISO 8601, for tests)")
    args = ap.parse_args(argv)

    index_path = Path(args.index)
    photos_dir = Path(args.photos_dir) if args.photos_dir else index_path.parent / "tw-photos"
    thumbs_dir = Path(args.thumbs_dir) if args.thumbs_dir else index_path.parent / "thumbs"

    try:
        index_html = index_path.read_text(encoding="utf-8")
        data = read_tw_data(index_html)
    except Exception as e:
        log(f"ERROR: cannot read TW_DATA from {index_path}: {e}")
        return 2
    existing_ids = {str(x.get("id")) for x in data if isinstance(x, dict)}
    skip_ids = load_skip_ids(Path(args.skip_ids))
    log(
        f"index.html: {len(data)} tweets / {sum(len(x.get('m') or []) for x in data)} photos "
        f"already listed (skip list: {len(skip_ids)})"
    )

    now_utc = None
    if args.now:
        parsed = dt.datetime.fromisoformat(args.now)
        now_utc = parsed.astimezone(dt.timezone.utc).replace(tzinfo=None) if parsed.tzinfo else parsed

    try:
        items = fetch_timeline(args.profile_url, existing_ids, max(1, args.max_pages))
    except Exception as e:
        log(f"ERROR: could not fetch timeline {args.profile_url}: {e}")
        return 2

    if not items:
        log("WARN: timeline returned no tweets (site layout change?); nothing changed")
        return 2

    candidates, skipped = select_new_tweets(items, existing_ids, skip_ids, now_utc)
    for sid, reason in skipped:
        log(f"  skip {sid}: {reason}")

    if not candidates:
        log("no new media tweets; index.html left untouched")
        return 1 if args.check else 0

    log(f"new media tweets: {len(candidates)}")
    print_candidates(candidates)

    if args.check:
        log(f"check: {len(candidates)} new media tweet(s) found; index.html not modified")
        return 0

    if args.dry_run:
        log(f"dry-run: would add {len(candidates)} tweet(s); index.html not written")
        return 0

    # Download/process media first; a tweet is added only when all of its own
    # media succeeded (otherwise it is retried on the next run).
    added: list[dict] = []
    photo_count = 0
    video_count = 0
    for c in candidates:
        photos_rel: list[str] = []
        if c["_photos"]:
            m = download_photos(c, photos_dir)
            if m is None:
                log(f"  skip adding {c['id']}: photo download incomplete (will retry next run)")
                continue
            photos_rel = m
        vids: list[dict] = []
        if c["_videos"]:
            with tempfile.TemporaryDirectory(prefix="pk-sync-") as tmpdir:
                vout = process_videos(c, thumbs_dir, Path(tmpdir))
            if vout is None:
                log(f"  skip adding {c['id']}: video processing incomplete (will retry next run)")
                continue
            vids = vout
        added.append(public_entry(c, photos_rel, vids))
        photo_count += len(photos_rel)
        video_count += len(vids)

    if not added:
        log("ERROR: new tweets found but no media could be processed; index.html left untouched")
        return 2

    merged = sort_tw_data(data + added)
    new_html = write_tw_data(index_html, merged)
    new_html = update_category_chip_counts(new_html, merged)
    if new_html != index_html:
        tmp = index_path.with_name(index_path.name + ".part")
        tmp.write_text(new_html, encoding="utf-8")
        tmp.replace(index_path)
        total_photos = sum(len(x.get("m") or []) for x in merged)
        log(
            f"wrote {index_path} (total tweets: {len(merged)}, photos: {total_photos}); "
            f"summary: added {len(added)} tweet(s), {photo_count} photo(s), {video_count} video(s)"
        )
    else:
        log("no change after patching; index.html left untouched")
    return 0


if __name__ == "__main__":
    sys.exit(main())
