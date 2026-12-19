#!/usr/bin/env python3
"""Sync new @glitterMH photo tweets from xitter.cf into the glittermh.com timeline.

Companion to sync_youtube.py for the 🗓️ timeline. Standard library + Pillow
(Pillow is only needed when photos are actually downloaded).

Source
  https://xitter.cf/glitterMH  (Nitter-style HTML). Page 1 lists the latest
  ~20 tweets; the "Load more" link carries a `cursor` for page 2. The script
  reads page 1 and, only when every tweet on the page is still unknown (i.e.
  the familiar older tweets have not been reached yet), follows the cursor to
  page 2 (capped at 2 pages).

Selection rule (same rule that built the existing TW_DATA)
  * The tweet id (status_id) must not already be in index.html's TW_DATA.
  * The tweet body must contain a YYMMDD date code (e.g. `261220`,
    `261215-16`) that is a real calendar date (year 2020..2039).
  * The tweet must have at least one photo attachment on pbs.twimg.com/media/.
  * April Fools filter: if the tweet date (UTC or KST) or the body date code is
    April 1 (0401), the tweet is kept only when its body has a `#민희` or
    `#MINHEE` hashtag (case-insensitive). Without it the tweet may be another
    idol's April Fools joke and is skipped. On other days hashtags are not
    required.

What a new tweet becomes
  * Photos are downloaded with `?name=orig`, EXIF-rotated, colour-managed to
    sRGB (RGB), shrunk to a long edge of at most 1600px and saved as JPEG
    quality 87 at tw-photos/{status_id}_{idx}.jpg (idx starts at 1).
  * An entry `{"id","d","t","ts","u","m","rt","fav"}` is added to the
    `<script id="tw-data" type="application/json">` array in index.html:
      id  status id
      d   event date from the body YYMMDD code, YYYYMMDD
      t   tweet text cleaned the same way as existing entries
          (hashtags removed, leading date code removed, whitespace collapsed)
      ts  tweet time in UTC, `YYYY-MM-DDTHH:MM:SS`
      u   https://x.com/glitterMH/status/{id}
      m   ["tw-photos/{id}_1.jpg", ...]
      rt  Retweets count from the timeline's tweet-stats row (0 when not shown)
      fav Likes (heart) count from the timeline's tweet-stats row (0 when not shown)
    The array is kept sorted by (d, ts) descending. index.html is only rewritten
    when something actually changed.

Modes / exit codes
  default      add new tweets (download photos + update index.html); exit 0,
               or 2 when the timeline could not be fetched/parsed.
  --dry-run    report what would be added; never writes; exit 0 (2 on error).
  --check      report new tweets; never writes. exit 0 if >=1 new tweet is
               found, exit 1 if there is nothing new (unchanged), exit 2 on
               a fetch/parse error.
"""

from __future__ import annotations

import argparse
import datetime as dt
import io
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from html.parser import HTMLParser
from pathlib import Path

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------
PROFILE_URL = "https://xitter.cf/glitterMH"
STATUS_URL = "https://x.com/glitterMH/status/{sid}"
DEFAULT_MAX_PAGES = 2
PAGE_DELAY = 1.5        # seconds between paginated requests
PHOTO_DELAY = 0.45      # seconds between photo downloads

MAX_EDGE = 1600
JPEG_QUALITY = 87

KST = dt.timezone(dt.timedelta(hours=9))

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
)
BASE_HEADERS = {
    "User-Agent": UA,
    "Accept-Language": "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7",
}

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_INDEX = REPO_ROOT / "index.html"
DEFAULT_PHOTOS_DIR = REPO_ROOT / "tw-photos"
PHOTO_URL_PREFIX = "tw-photos"

TW_DATA_RE = re.compile(
    r'(<script id="tw-data" type="application/json">)(.*?)(</script>)', re.S
)

# Body date code: YYMMDD, optionally with a range end `-16` / `~16`.
EVENT_RE = re.compile(r"(?<!\d)(\d{2})(\d{2})(\d{2})(?:\s*[-~–]\s*(\d{1,2}))?(?!\d)")

# `#민희` or `#MINHEE` (case-insensitive), not as the prefix of a longer tag.
MINHEE_TAG_RE = re.compile(r"#(?:민희|minhee)(?![0-9A-Za-z가-힣_])", re.IGNORECASE)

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


def log(msg: str) -> None:
    print(msg, flush=True)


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
# Timeline HTML parser (stdlib only)
# ---------------------------------------------------------------------------
class _TimelineParser(HTMLParser):
    """Extract timeline items and the 'Load more' link from xitter HTML.

    Each item: {"id", "date_title", "content", "media", "pinned"}.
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
        self._more_level: int | None = None
        self._content_parts: list[str] = []
        self._stat_level: int | None = None
        self._stat_kind: str | None = None
        self._stat_parts: list[str] = []

    # -- helpers ----------------------------------------------------------
    @staticmethod
    def _classes(attrs: dict) -> set[str]:
        return set((attrs.get("class") or "").split())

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
        self._content_parts = []
        self._content_level = None
        self._attach_level = None
        self._date_level = None
        self._stat_level = None
        self._stat_kind = None
        self._stat_parts = []

    # -- HTMLParser API ---------------------------------------------------
    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        classes = self._classes(d)
        if tag == "br" and self._item is not None and self._content_level is not None:
            self._content_parts.append("\n")
        if tag not in VOID_TAGS:
            self._stack.append((tag, classes))
        level = len(self._stack)

        if self._more_level is None and "show-more" in classes:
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
                    "media": [],
                    "pinned": False,
                    "rt": 0,
                    "fav": 0,
                }
                self._item_level = level
                self._content_parts = []
                self._content_level = None
                self._attach_level = None
                self._date_level = None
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
        elif "attachments" in classes:
            self._attach_level = level
        elif tag == "a" and "still-image" in classes and self._attach_level is not None:
            href = d.get("href") or ""
            if "pbs.twimg.com/media/" in href:
                self._item["media"].append(href)
        elif "tweet-stat" in classes and self._stat_level is None:
            self._stat_level = level
            self._stat_kind = None
            self._stat_parts = []
        elif self._stat_level is not None:
            if "icon-retweet" in classes:
                self._stat_kind = "rt"
            elif "icon-heart" in classes:
                self._stat_kind = "fav"

    def handle_startendtag(self, tag, attrs):
        # <img ... />, <br/> etc. never open a scope
        return

    def handle_data(self, data):
        if self._item is not None and self._content_level is not None:
            self._content_parts.append(data)
        if self._item is not None and self._stat_level is not None:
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
                if self._content_level == level and t == "div":
                    self._content_level = None
                if self._attach_level == level and t == "div":
                    self._attach_level = None
                if self._date_level == level:
                    self._date_level = None
                if self._stat_level == level:
                    self._finish_stat()
                if "timeline-item" in classes and self._item_level == level:
                    self._finish_item()
            if self._more_level == level and "show-more" in classes:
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
            return dt.datetime(
                int(m.group(3)), mon, int(m.group(2)), hour, int(m.group(5))
            )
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


def find_event_date(text: str) -> tuple[str, str] | None:
    """First valid YYMMDD date code in the text -> ('YYMMDD', 'YYYYMMDD')."""
    for m in EVENT_RE.finditer(text or ""):
        yy, mm, dd = int(m.group(1)), int(m.group(2)), int(m.group(3))
        year = 2000 + yy
        if not (2020 <= year <= 2039 and 1 <= mm <= 12 and 1 <= dd <= 31):
            continue
        try:
            dt.date(year, mm, dd)
        except ValueError:
            continue
        return m.group(1) + m.group(2) + m.group(3), f"{year:04d}{mm:02d}{dd:02d}"
    return None


def clean_text(content: str) -> str:
    c = content or ""
    c = re.sub(r"#\S+", "", c)
    c = re.sub(r"^\s*\d{6}(?:\s*[-~–]\s*\d{1,2})?\s*", "", c)
    c = re.sub(r"\s+", " ", c).strip()
    return c


def has_minhee_tag(content: str) -> bool:
    return bool(MINHEE_TAG_RE.search(content or ""))


def is_april_fools(release: dt.datetime | None, body_date: str | None) -> bool:
    """True when the tweet date (UTC or KST) or the body date code is April 1."""
    if body_date and body_date[4:8] == "0401":
        return True
    if release is not None:
        if release.month == 4 and release.day == 1:
            return True
        kst = release + dt.timedelta(hours=9)
        if kst.month == 4 and kst.day == 1:
            return True
    return False


def normalize_photo_url(url: str) -> str:
    """Force `?name=orig` on a pbs.twimg.com media URL."""
    base = url.split("?", 1)[0].split("#", 1)[0]
    return base + "?name=orig"


def tweet_to_candidate(raw: dict, now_utc: dt.datetime | None = None) -> tuple[dict | None, str]:
    """Apply the content/photo rules to one parsed timeline item.

    Returns (candidate, reason). `candidate` is None when the tweet is skipped;
    `reason` is a short explanation for logs.
    """
    sid = raw.get("id") or ""
    content = raw.get("content") or ""
    media = [normalize_photo_url(u) for u in (raw.get("media") or [])
             if "pbs.twimg.com/media/" in u]

    if not media:
        return None, "no photo"

    ev = find_event_date(content)
    if ev is None:
        return None, "no YYMMDD date code in body"
    code, d = ev

    release = parse_tweet_datetime(raw.get("date_title") or "")
    if is_april_fools(release, d):
        if not has_minhee_tag(content):
            return None, "April Fools without #민희/#MINHEE"
        release_note = " (April Fools + #민희 tag)"
    else:
        release_note = ""

    release_used = release if release is not None else (now_utc or dt.datetime.now(dt.timezone.utc).replace(tzinfo=None))
    ts = release_used.strftime("%Y-%m-%dT%H:%M:%S")

    cand = {
        "id": sid,
        "d": d,
        "t": clean_text(content),
        "ts": ts,
        "u": STATUS_URL.format(sid=sid),
        "m": [f"{PHOTO_URL_PREFIX}/{sid}_{i}.jpg" for i in range(1, len(media) + 1)],
        "rt": int(raw.get("rt") or 0),
        "fav": int(raw.get("fav") or 0),
        "_media_urls": media,
        "_code": code,
        "_note": release_note,
        "_release_parsed": release is not None,
    }
    return cand, "ok"


# ---------------------------------------------------------------------------
# index.html TW_DATA read / write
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


def download_tweet_photos(cand: dict, photos_dir: Path, photo_delay: float = PHOTO_DELAY) -> list[str] | None:
    """Download every photo of a candidate tweet. Returns the m-list or None."""
    sid = cand["id"]
    media_urls = [u for u in cand.pop("_media_urls")]
    saved: list[str] = []
    for idx, url in enumerate(media_urls, 1):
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
# Sync planning
# ---------------------------------------------------------------------------
def fetch_timeline(profile_url: str, existing_ids: set[str], max_pages: int) -> list[dict]:
    """Fetch page 1 and, if still in unknown territory, up to max_pages total.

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
        # Stop once this page contains a tweet we already have in TW_DATA.
        if any(it["id"] in existing_ids for it in items):
            break
        url = urllib.parse.urljoin(final_url or url, more_href)
    return all_items


def select_new_tweets(items: list[dict], existing_ids: set[str], now_utc: dt.datetime | None = None):
    """Return candidates to add (page order: newest first) and skip log lines."""
    candidates: list[dict] = []
    skipped: list[tuple[str, str]] = []
    seen: set[str] = set()
    for raw in items:
        sid = raw.get("id") or ""
        if not sid or sid in existing_ids or sid in seen:
            continue
        seen.add(sid)
        cand, reason = tweet_to_candidate(raw, now_utc)
        if cand is None:
            skipped.append((sid, reason))
            continue
        candidates.append(cand)
    return candidates, skipped


def public_entry(cand: dict) -> dict:
    return {
        "id": cand["id"],
        "d": cand["d"],
        "t": cand["t"],
        "ts": cand["ts"],
        "u": cand["u"],
        "m": cand["m"],
        "rt": cand.get("rt", 0),
        "fav": cand.get("fav", 0),
    }


def print_candidates(candidates: list[dict]) -> None:
    for c in candidates:
        note = c.get("_note") or ""
        log(
            f"  + {c['id']} | {c['d']} (code {c['_code']}) | {c['t'] or '(no text)'} "
            f"| {len(c['m'])} photo(s) | RT {c.get('rt', 0)} · ♥ {c.get('fav', 0)}{note}"
        )


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Sync new @glitterMH photo tweets from xitter.cf into index.html"
    )
    ap.add_argument("--index", default=str(DEFAULT_INDEX), help="path to index.html")
    ap.add_argument(
        "--photos-dir",
        default=None,
        help="destination folder for photos (default: <index dir>/tw-photos)",
    )
    ap.add_argument("--check", action="store_true",
                    help="exit 0 if >=1 new tweet, exit 1 if nothing new (no writes)")
    ap.add_argument("--dry-run", action="store_true",
                    help="report new tweets without downloading or writing")
    ap.add_argument("--max-pages", type=int, default=DEFAULT_MAX_PAGES,
                    help="max profile pages to read (default 2)")
    ap.add_argument("--profile-url", default=PROFILE_URL,
                    help="timeline URL (default https://xitter.cf/glitterMH)")
    ap.add_argument("--now", default=None,
                    help="override current UTC time (ISO 8601, for tests)")
    args = ap.parse_args(argv)

    index_path = Path(args.index)
    photos_dir = Path(args.photos_dir) if args.photos_dir else index_path.parent / "tw-photos"

    try:
        index_html = index_path.read_text(encoding="utf-8")
        data = read_tw_data(index_html)
    except Exception as e:
        log(f"ERROR: cannot read TW_DATA from {index_path}: {e}")
        return 2
    existing_ids = {str(x.get("id")) for x in data if isinstance(x, dict)}
    log(f"index.html: {len(data)} tweets / {sum(len(x.get('m') or []) for x in data)} photos already listed")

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

    candidates, skipped = select_new_tweets(items, existing_ids, now_utc)
    for sid, reason in skipped:
        log(f"  skip {sid}: {reason}")

    if not candidates:
        log("no new photo tweets; index.html left untouched")
        return 1 if args.check else 0

    log(f"new photo tweets: {len(candidates)}")
    print_candidates(candidates)

    if args.check:
        log(f"check: {len(candidates)} new photo tweet(s) found; index.html not modified")
        return 0

    if args.dry_run:
        log(f"dry-run: would add {len(candidates)} tweet(s); index.html not written")
        return 0

    # Download photos first; a tweet is added only when all of its photos succeed.
    added: list[dict] = []
    photo_count = 0
    for c in candidates:
        m = download_tweet_photos(c, photos_dir)
        if m is None:
            log(f"  skip adding {c['id']}: photo download incomplete (will retry next run)")
            continue
        c["m"] = m
        photo_count += len(m)
        added.append(public_entry(c))

    if not added:
        log("ERROR: new tweets found but no photos could be downloaded; index.html left untouched")
        return 2

    merged = sort_tw_data(data + added)
    new_html = write_tw_data(index_html, merged)
    if new_html != index_html:
        tmp = index_path.with_name(index_path.name + ".part")
        tmp.write_text(new_html, encoding="utf-8")
        tmp.replace(index_path)
        total_photos = sum(len(x.get("m") or []) for x in merged)
        log(
            f"wrote {index_path} (total tweets: {len(merged)}, photos: {total_photos}); "
            f"summary: added {len(added)} tweet(s), {photo_count} photo(s)"
        )
    else:
        log("no change after patching; index.html left untouched")
    return 0


if __name__ == "__main__":
    sys.exit(main())
