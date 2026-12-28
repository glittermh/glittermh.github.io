#!/usr/bin/env python3
"""Sync new YouTube uploads from @glittermh into the static index.html video grid.

Standard library only (runs on GitHub Actions `ubuntu-latest` with no cookies,
no API key, no pip install).

How it finds new regular videos (Shorts excluded):
  1. Channel "Videos" tab HTML (https://www.youtube.com/@glittermh/videos):
     the `ytInitialData` JSON lists the latest ~30 regular uploads. Shorts are
     not part of this tab, so anything listed here is a regular video.
  2. Channel RSS feed (https://www.youtube.com/feeds/videos.xml?channel_id=...):
     the latest 15 uploads with exact titles and UTC publish times. This can
     include Shorts, so feed-only candidates are checked with the /shorts/{id}
     probe: YouTube answers 303 -> /watch?v=ID for a regular video and 200 for
     a Short.
Either source alone is enough; both together give titles, dates and ordering.

For every new regular video a <a class="vid-card"> block is inserted into
<div id="vid-grid" class="vid-grid"> with the same markup and title cleanup
rule that produced the existing cards, and the "전체 (N)" chip is recounted.

Ordering rules:
  * The grid DOM is kept sorted by event date (the `vid-date` code, e.g.
    `261115-21`) DESCENDING. For range codes the END day (`21`) is the sort
    key. Same-date cards keep their earlier order.
  * `data-new="1"` .. `data-new="10"` mark the 10 most recent YouTube uploads
    (newest = 1) for the "New" chip. A newly added video becomes data-new="1"
    and existing ranks shift +1; anything past 10 drops its data-new.
  * `data-views="<int>"` holds the YouTube view count used by the 최신순·인기순
    sort toggle. New cards receive the count shown on the channel /videos tab
    (exact when YouTube prints the full number, rounded when it prints e.g. 3.2K).
index.html is only rewritten when something actually changed.
"""

from __future__ import annotations

import argparse
import datetime as dt
import html
import json
import re
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

# ---------------------------------------------------------------------------
# Channel / site constants
# ---------------------------------------------------------------------------
CHANNEL_HANDLE = "@glittermh"
CHANNEL_ID = "UCJnoAYKsLJWk_3MKBMOFzng"
VIDEOS_TAB_URL = f"https://www.youtube.com/{CHANNEL_HANDLE}/videos"
RSS_URL = f"https://www.youtube.com/feeds/videos.xml?channel_id={CHANNEL_ID}"
SHORTS_URL = "https://www.youtube.com/shorts/{vid}"
WATCH_URL = "https://www.youtube.com/watch?v={vid}"

KST = dt.timezone(dt.timedelta(hours=9))

UA = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0 Safari/537.36"
)
BASE_HEADERS = {
    "User-Agent": UA,
    "Accept-Language": "en-US,en;q=0.9",
}

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_INDEX = REPO_ROOT / "index.html"
GRID_ANCHOR = '    <div id="vid-grid" class="vid-grid">\n'


def log(msg: str) -> None:
    print(msg, flush=True)


# ---------------------------------------------------------------------------
# HTTP helpers
# ---------------------------------------------------------------------------
class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """Return the 3xx response as an HTTPError instead of following it."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):  # noqa: D401
        return None


_NO_REDIRECT_OPENER = urllib.request.build_opener(_NoRedirect)


def http_get(url: str, tries: int = 3, timeout: int = 40, headers: dict | None = None):
    """GET a URL with simple retries on transient failures (5xx, 429, network).

    Returns (status, final_url, body_bytes) for 2xx responses.
    Raises the last error if every attempt fails.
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


def probe_is_short(vid: str, tries: int = 3) -> str:
    """Classify a video id as 'regular', 'short' or 'unknown' via /shorts/{id}.

    YouTube redirects /shorts/{id} to /watch?v={id} (303) for a regular
    upload and serves 200 for an actual Short.
    """
    url = SHORTS_URL.format(vid=vid)
    last_err: Exception | None = None
    for attempt in range(1, tries + 1):
        try:
            req = urllib.request.Request(url, headers=BASE_HEADERS, method="HEAD")
            with _NO_REDIRECT_OPENER.open(req, timeout=30) as resp:
                status = resp.status
                loc = resp.headers.get("Location", "")
        except urllib.error.HTTPError as e:
            status = e.code
            loc = e.headers.get("Location", "") if e.headers else ""
        except Exception as e:
            last_err = e
            time.sleep(2 * attempt)
            continue

        if status == 200:
            return "short"
        if 300 <= status < 400:
            if "/watch" in loc or f"v={vid}" in loc:
                return "regular"
            return "unknown"
        if status == 404:
            return "unknown"
        last_err = RuntimeError(f"HTTP {status}")
        time.sleep(2 * attempt)
    log(f"  shorts probe failed for {vid}: {last_err}")
    return "unknown"


# ---------------------------------------------------------------------------
# Source parsers
# ---------------------------------------------------------------------------
def _extract_json_after(text: str, marker: str):
    """Return the JSON object that starts after `marker` in `text`."""
    i = text.find(marker)
    if i < 0:
        return None
    j = text.find("{", i)
    if j < 0:
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(text[j:])
        return obj
    except json.JSONDecodeError:
        return None


def _collect_lockups(node, out: list) -> None:
    if isinstance(node, dict):
        lv = node.get("lockupViewModel")
        if isinstance(lv, dict):
            out.append(lv)
        for v in node.values():
            _collect_lockups(v, out)
    elif isinstance(node, list):
        for v in node:
            _collect_lockups(v, out)


def parse_compact_views(text: str) -> int | None:
    """Turn a YouTube view string like '3.2K views' / '1.2 thousand views' into an int."""
    m = re.search(r"([\d.,]+)\s*(K|M|B|thousand|million|billion)?\s*views?", text, re.I)
    if not m:
        return None
    try:
        n = float(m.group(1).replace(",", ""))
    except ValueError:
        return None
    unit = (m.group(2) or "").lower()
    mult = {"": 1, "k": 1000, "thousand": 1000, "m": 10**6, "million": 10**6, "b": 10**9, "billion": 10**9}[unit]
    return int(round(n * mult))


def lockup_view_count(lv: dict) -> int | None:
    """View count from a channel /videos lockup metadata row, when YouTube includes it."""
    md = lv.get("metadata", {}).get("lockupMetadataViewModel", {})
    rows = md.get("metadata", {}).get("contentMetadataViewModel", {}).get("metadataRows", []) or []
    for row in rows:
        for part in row.get("metadataParts", []) or []:
            for candidate in (part.get("accessibilityLabel") or "", (part.get("text") or {}).get("content") or ""):
                if "view" not in candidate.lower():
                    continue
                exact = re.search(r"([\d,]+)\s*views?", candidate)
                if exact:
                    return int(exact.group(1).replace(",", ""))
                v = parse_compact_views(candidate)
                if v is not None:
                    return v
    return None


def parse_videos_tab(page_html: str) -> list[dict]:
    """Return [{'id', 'title', 'views'}] from the channel /videos tab, newest first."""
    data = _extract_json_after(page_html, "ytInitialData")
    if not isinstance(data, dict):
        raise ValueError("ytInitialData not found in videos tab HTML")
    lockups: list = []
    _collect_lockups(data, lockups)
    videos = []
    seen = set()
    for lv in lockups:
        vid = lv.get("contentId")
        if not isinstance(vid, str) or not re.fullmatch(r"[\w-]{11}", vid):
            continue
        if vid in seen:
            continue
        ctype = lv.get("contentType", "")
        if ctype and "VIDEO" not in ctype.upper():
            # e.g. LOCKUP_CONTENT_TYPE_PLAYLIST / SHORT
            continue
        md = lv.get("metadata", {}).get("lockupMetadataViewModel", {})
        title = md.get("title", {}).get("content")
        if not isinstance(title, str) or not title.strip():
            continue
        seen.add(vid)
        videos.append({"id": vid, "title": title.strip(), "views": lockup_view_count(lv)})
    return videos


def parse_rss(xml_text: str) -> list[dict]:
    """Return [{'id', 'title', 'published'(aware datetime)}] from the RSS feed."""
    import xml.etree.ElementTree as ET

    ns = {
        "atom": "http://www.w3.org/2005/Atom",
        "yt": "http://www.youtube.com/xml/schemas/2015",
        "media": "http://search.yahoo.com/mrss/",
    }
    root = ET.fromstring(xml_text)
    entries = []
    for e in root.findall("atom:entry", ns):
        vid = e.findtext("yt:videoId", default="", namespaces=ns).strip()
        title = e.findtext("atom:title", default="", namespaces=ns).strip()
        pub = e.findtext("atom:published", default="", namespaces=ns).strip()
        if not vid or not title:
            continue
        published = None
        if pub:
            try:
                published = dt.datetime.fromisoformat(pub)
                if published.tzinfo is None:
                    published = published.replace(tzinfo=dt.timezone.utc)
            except ValueError:
                published = None
        entries.append({"id": vid, "title": title, "published": published})
    return entries


def fetch_video_sources() -> tuple[list[dict] | None, list[dict] | None]:
    """Fetch both sources; either may be None if it fails."""
    tab = None
    try:
        status, _, body = http_get(VIDEOS_TAB_URL)
        tab = parse_videos_tab(body.decode("utf-8", errors="replace"))
        log(f"videos tab: {len(tab)} regular videos listed")
    except Exception as e:
        log(f"WARN videos tab unavailable: {e}")

    feed = None
    try:
        status, _, body = http_get(RSS_URL)
        feed = parse_rss(body.decode("utf-8", errors="replace"))
        log(f"rss feed: {len(feed)} entries")
    except Exception as e:
        log(f"WARN rss feed unavailable: {e}")

    return tab, feed


def fetch_upload_date_kst(vid: str) -> dt.date | None:
    """Last-resort upload date lookup from the watch page."""
    try:
        _, _, body = http_get(WATCH_URL.format(vid=vid), tries=1, timeout=25)
    except Exception as e:
        log(f"  watch page lookup failed for {vid}: {e}")
        return None
    text = body.decode("utf-8", errors="replace")
    for pattern in (
        r'"uploadDate":"(\d{4}-\d{2}-\d{2})T',
        r'itemprop="datePublished"\s+content="(\d{4}-\d{2}-\d{2})',
        r'"publishDate":"(\d{4}-\d{2}-\d{2})',
    ):
        m = re.search(pattern, text)
        if m:
            try:
                return dt.date.fromisoformat(m.group(1))
            except ValueError:
                pass
    # ytInitialData style: "publishDate":{"simpleText":"Dec 14, 2026"}
    for pattern in (
        r'"publishDate":\{"simpleText":"([^"]+)"\}',
        r'"dateText":\{"simpleText":"([^"]+)"\}',
    ):
        m = re.search(pattern, text)
        if m:
            raw = m.group(1).strip()
            for fmt in ("%b %d, %Y", "%B %d, %Y", "%Y. %m. %d."):
                try:
                    return dt.datetime.strptime(raw, fmt).date()
                except ValueError:
                    pass
    return None


# ---------------------------------------------------------------------------
# Title / date rules (identical to the rule used to build the existing cards)
# ---------------------------------------------------------------------------
def clean_title(t: str) -> str:
    s = re.sub(r"^\d{6}(?:-\d{2})?\s+", "", t).strip()
    is_sero = bool(re.search(r"민희\s+세로\s+직캠", s))
    s = re.sub(r"\s*민희\s*(?:(?:세로|커버)\s*)?직캠.*$", "", s).strip()
    s = re.sub(r"^크래비티\s+", "", s).strip()
    s = re.sub(r"\s+크래비티$", "", s).strip()
    if is_sero:
        s += " (세로)"
    return s


def parse_title_code(title: str) -> str | None:
    """Leading YYMMDD / YYMMDD-DD event code, e.g. '261115-21'. Validated."""
    t = title.strip()
    m = re.match(r"^(\d{6})(?:-\d{2,4})?(?=\s|$)", t)
    if not m:
        return None
    code = t.split()[0]
    mm, dd = int(code[2:4]), int(code[4:6])
    if not (1 <= mm <= 12 and 1 <= dd <= 31):
        return None
    return code


def yymmdd(d: dt.date) -> str:
    return d.strftime("%y%m%d")


# ---------------------------------------------------------------------------
# HTML rendering / patching
# ---------------------------------------------------------------------------
def find_existing_ids(index_html: str) -> set[str]:
    return set(re.findall(r'href="https://www\.youtube\.com/watch\?v=([\w-]{11})"', index_html))


def render_card(vid: str, raw_title: str, code: str, year: str, views: int | None = None,
                cat: str | None = None, sub: str | None = None,
                display_title: str | None = None) -> str:
    esc_title = html.escape(raw_title, quote=True)
    esc_clean = html.escape(display_title if display_title else clean_title(raw_title), quote=True)
    views_attr = f' data-views="{int(views)}"' if views is not None else ""
    cat_attr = f' data-cat="{html.escape(cat, quote=True)}"' if cat else ""
    if cat:
        ch_line = f'<span class="vid-ch">{html.escape(cat)}</span>'
    else:
        ch_line = '<span class="vid-ch" style="display:none"></span>'
    sub_line = f'\n          <p class="vid-sub">{html.escape(sub)}</p>' if sub else ""
    return f'''      <a class="vid-card" href="https://www.youtube.com/watch?v={vid}" target="_blank" rel="noopener" data-year="{year}"{views_attr}{cat_attr}>
        <div class="vid-thumb"><img src="https://i.ytimg.com/vi/{vid}/hqdefault.jpg" loading="lazy" alt="{esc_title}"></div>
        <div class="vid-body">
          <div class="vid-meta">
            {ch_line}
            <span class="vid-date">{html.escape(code)}</span>
          </div>
          <p class="vid-title">{esc_clean}</p>{sub_line}
        </div>
      </a>'''


def _ymd_key(y: int, m: int, d: int, end_day: int = 0) -> int:
    """Validate (y, m, d); if end_day is given use it (rolling over month/year)."""
    if not (y >= 2000 and 1 <= m <= 12 and 1 <= d <= 31):
        return 0
    if end_day:
        if end_day >= d:
            d = end_day
        else:
            m += 1
            if m > 12:
                m = 1
                y += 1
            d = end_day
    try:
        dt.date(y, m, d)
    except ValueError:
        return 0
    return y * 10000 + m * 100 + d


def event_date_key(code: str) -> int:
    """Sort key (YYYYMMDD) from a vid-date code like '261121' or '261115-21'.

    Range codes ('YYMMDD-DD' / 'YYYY.MM.DD-DD') sort by their END day.
    """
    t = (code or "").strip()
    m = re.match(r"^(\d{4})[.\-/](\d{1,2})[.\-/](\d{1,2})(?:\s*[-~\u2013]\s*(\d{1,2}))?", t)
    if m:
        return _ymd_key(int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)) if m.group(4) else 0)
    m = re.match(r"^(\d{2})(\d{2})(\d{2})(?:\s*[-~\u2013]\s*(\d{1,2}))?", t)
    if m:
        return _ymd_key(2000 + int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)) if m.group(4) else 0)
    return 0


def card_date_key(card: str) -> int:
    m = re.search(r'<span class="vid-date">([^<]*)</span>', card)
    return event_date_key(m.group(1) if m else "")


CHIP_RE = re.compile(
    r'(<button class="chip[^"]*" data-vfilter="all" type="button">전체 \()\d+(\)</button>)'
)
CARD_RE = re.compile(r'<a class="vid-card".*?</a>', re.S)
# The grid is followed by `#vid-empty` (since 2026-12-20) and then `#vid-pager`.
GRID_RE = re.compile(
    r'(<div id="vid-grid" class="vid-grid">\n)(.*?)(\n    </div>\n    <div id="vid-(?:empty|pager)")',
    re.S,
)

# Optional per-video card metadata the channel page cannot tell us:
#   cat = 딱지 (콘서트 · 행사 · 팬싸), sub = .vid-sub 행사·콘서트명,
#   title = .vid-title 수동 지정 (생략하면 clean_title(원본 제목)).
# Add an id here right after a new upload when its event is known; otherwise
# the card is rendered with the 딱지 hidden and no .vid-sub line.
KNOWN_META: dict[str, dict] = {
    "JivUSFAsI_M": {"cat": "콘서트", "sub": "Wish Upon A Star", "title": "Christmastide"},
    "G1aSB2BJ4XA": {"cat": "콘서트", "title": "What is Love? (TWICE)"},
    "qCjlnoAMCAw": {"cat": "콘서트", "title": "화이트(White)"},
}
NEW_ATTR_RE = re.compile(r'\s+data-new="\d+"')


def _set_new_attr(card: str, rank: int | None) -> str:
    """Set (or remove) data-new on a card's opening <a ...> tag."""
    op_end = card.find(">") + 1
    op = NEW_ATTR_RE.sub("", card[:op_end])
    if rank is not None:
        op = op[:-1] + f' data-new="{rank}">'
    return op + card[op_end:]


def apply_cards(index_html: str, cards: list[str]) -> str:
    """Insert new cards (newest upload first), renumber data-new, sort by event date."""
    m = GRID_RE.search(index_html)
    if m is None:
        raise SystemExit("ERROR: vid-grid anchor not found in index.html; refusing to edit")
    existing = CARD_RE.findall(m.group(2))
    k = len(cards)

    # New uploads take data-new 1..k (capped at 10); existing ranks shift by k.
    merged: list[str] = []
    for idx, card in enumerate(cards, start=1):
        merged.append(_set_new_attr(card, idx if idx <= 10 else None))
    for card in existing:
        dm = re.search(r'data-new="(\d+)"', card[: card.find(">") + 1])
        if dm:
            rank = int(dm.group(1)) + k
            merged.append(_set_new_attr(card, rank if rank <= 10 else None))
        else:
            merged.append(card)

    # Stable sort: event date (END day for ranges) descending; ties keep list order.
    merged = [c for _, c in sorted(enumerate(merged), key=lambda t: (-card_date_key(t[1]), t[0]))]

    new_grid = m.group(1) + "\n".join("      " + c.strip() for c in merged) + m.group(3)
    index_html = index_html[: m.start()] + new_grid + index_html[m.end():]

    total = len(re.findall(r'<a class="vid-card"', index_html))
    new_html, n = CHIP_RE.subn(lambda mm: f"{mm.group(1)}{total}{mm.group(2)}", index_html)
    if n != 1:
        raise SystemExit(f"ERROR: expected exactly 1 '전체 (N)' chip, found {n}")
    return new_html


# ---------------------------------------------------------------------------
# Sync planning
# ---------------------------------------------------------------------------
def plan_new_videos(tab: list[dict] | None, feed: list[dict] | None, existing: set[str], now_kst: dt.datetime):
    """Decide which candidates to add, returned oldest-first (so each prepend
    leaves the newest on top)."""
    tab_ids = {v["id"]: v for v in (tab or [])}
    feed_ids = {e["id"]: e for e in (feed or [])}

    # Oldest-first candidate order:
    #  - videos-tab-only entries are older than the RSS window -> first, oldest first
    #  - RSS entries follow, oldest first
    order: list[str] = []
    seen: set[str] = set()
    if tab:
        for v in reversed(tab):
            if v["id"] not in feed_ids and v["id"] not in seen:
                order.append(v["id"])
                seen.add(v["id"])
    if feed:
        for e in reversed(feed):
            if e["id"] not in seen:
                order.append(e["id"])
                seen.add(e["id"])

    items = []
    for vid in order:
        if vid in existing:
            continue
        title = None
        if vid in tab_ids:
            title = tab_ids[vid]["title"]
            kind = "regular"
        else:
            kind = probe_is_short(vid)
            if kind == "regular" and vid in feed_ids:
                title = feed_ids[vid]["title"]
        if kind != "regular":
            log(f"  skip {vid} ({kind}): {'(from RSS)' if vid in feed_ids else ''} not a regular video")
            continue
        if not title:
            log(f"  skip {vid}: no title available")
            continue
        title = re.sub(r"\s+", " ", title).strip()

        published = feed_ids[vid].get("published") if vid in feed_ids else None
        code = parse_title_code(title)
        source = "title"
        if code is None:
            # Fallback: upload date YYMMDD (KST)
            if published is not None:
                code = yymmdd(published.astimezone(KST).date())
                source = "rss upload date"
            else:
                d = fetch_upload_date_kst(vid)
                if d is None:
                    d = now_kst.date()
                    source = "today (fallback)"
                else:
                    source = "watch page upload date"
                code = yymmdd(d)
        year = "20" + code[:2]
        meta = KNOWN_META.get(vid, {})
        items.append({
            "id": vid,
            "title": title,
            "code": code,
            "year": year,
            "code_source": source,
            "views": tab_ids[vid].get("views") if vid in tab_ids else None,
            "cat": meta.get("cat"),
            "sub": meta.get("sub"),
            "display_title": meta.get("title"),
        })
    return items


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Sync new @glittermh YouTube videos into index.html")
    ap.add_argument("--index", default=str(DEFAULT_INDEX), help="path to index.html")
    ap.add_argument("--dry-run", action="store_true", help="report changes without writing")
    ap.add_argument("--now", default=None, help="override current time (ISO 8601, for tests)")
    args = ap.parse_args(argv)

    index_path = Path(args.index)
    index_html = index_path.read_text(encoding="utf-8")
    existing = find_existing_ids(index_html)
    log(f"index.html: {len(existing)} videos already listed")

    if args.now:
        now_kst = dt.datetime.fromisoformat(args.now).astimezone(KST)
    else:
        now_kst = dt.datetime.now(KST)

    tab, feed = fetch_video_sources()
    if tab is None and feed is None:
        log("ERROR: neither the videos tab nor the RSS feed could be fetched; nothing changed")
        return 1

    items = plan_new_videos(tab, feed, existing, now_kst)

    if not items:
        log("no new videos; index.html left untouched")
        return 0

    log(f"new regular videos: {len(items)}")
    cards = []
    for it in reversed(items):  # newest upload first (gets data-new="1")
        log(f"  + {it['id']} | {it['code']} (from {it['code_source']}) | {it['title']} -> {it.get('display_title') or clean_title(it['title'])}")
    for it in reversed(items):  # newest upload first -> data-new="1"
        cards.append(render_card(it["id"], it["title"], it["code"], it["year"], it.get("views"),
                                 cat=it.get("cat"), sub=it.get("sub"),
                                 display_title=it.get("display_title")))

    new_html = apply_cards(index_html, cards)
    if args.dry_run:
        log(f"dry-run: would add {len(items)} card(s); index.html not written")
        for c in cards:
            print(c)
        return 0

    if new_html != index_html:
        index_path.write_text(new_html, encoding="utf-8")
        total = len(re.findall(r'<a class="vid-card"', new_html))
        log(f"wrote {index_path} (total videos: {total})")
    else:
        log("no change after patching; index.html left untouched")
    return 0


if __name__ == "__main__":
    sys.exit(main())
