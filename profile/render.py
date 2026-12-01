#!/usr/bin/env python3
"""
Animated SVG Profile Card Generator for GitHub Profile README.

Generates all animated SVG cards into profile/cards/ using:
- GitHub GraphQL API (with GITHUB_TOKEN) + achievements HTML scrape + avatar fetch,
  falling back cleanly to clearly labelled sample data when offline or unconfigured.
- fontTools for exact hmtx text width measurement and per-card WOFF font subsetting.
- Pillow for avatar image processing and ~450-tile colour sampling.
- Pure CSS keyframes + SMIL animations (zero JavaScript, GitHub image-sandbox safe),
  plus prefers-reduced-motion support and STATIC=1 final-frame mode.
"""

from __future__ import annotations

import base64
import datetime as dt
import html
import io
import json
import math
import os
import random
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any
from xml.sax.saxutils import escape as xml_escape

from fontTools import subset as ft_subset
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent.parent
PROFILE_DIR = Path(__file__).resolve().parent
FONTS_DIR = PROFILE_DIR / "fonts"
CARDS_DIR = PROFILE_DIR / "cards"
CONFIG_PATH = PROFILE_DIR / "config.json"
ICONS_PATH = PROFILE_DIR / "icons.json"

STATIC_MODE = os.environ.get("STATIC", "0") == "1"

# Palette constants (strictly charcoal + warm cream + tangerine/butter/sage/blush)
BG = "#0F1012"
SURFACE = "#15171B"
SURFACE_2 = "#1B1E23"
BORDER = "#26292E"
TEXT = "#F3EEE6"
MUTED = "#A29C94"
TANGERINE = "#FF8A3D"
BUTTER = "#FFD45C"
SAGE = "#8FD694"
BLUSH = "#FF9EB1"
HEAT = ["#1C1E22", "#2E4429", "#4C7A38", "#8FD694", "#FFD45C", "#FF8A3D"]

FONT_FILES = {
    "bricolage-500": FONTS_DIR / "bricolage-grotesque-latin-500-normal.woff",
    "bricolage-700": FONTS_DIR / "bricolage-grotesque-latin-700-normal.woff",
    "bricolage-800": FONTS_DIR / "bricolage-grotesque-latin-800-normal.woff",
    "fragment-400": FONTS_DIR / "fragment-mono-latin-400-normal.woff",
}

FONT_CSS_META = {
    "bricolage-500": ("Bricolage Grotesque", 500),
    "bricolage-700": ("Bricolage Grotesque", 700),
    "bricolage-800": ("Bricolage Grotesque", 800),
    "fragment-400": ("Fragment Mono", 400),
}


# ---------------------------------------------------------------------------
# Color utilities
# ---------------------------------------------------------------------------

def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_to_hex(r: int, g: int, b: int) -> str:
    return f"#{max(0, min(255, r)):02X}{max(0, min(255, g)):02X}{max(0, min(255, b)):02X}"


def rel_luminance(hex_color: str) -> float:
    r, g, b = hex_to_rgb(hex_color)
    def lin(c: int) -> float:
        s = c / 255.0
        return s / 12.92 if s <= 0.03928 else ((s + 0.055) / 1.055) ** 2.4
    return 0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b)


def darken_hex(hex_color: str, factor: float) -> str:
    r, g, b = hex_to_rgb(hex_color)
    return rgb_to_hex(int(r * factor), int(g * factor), int(b * factor))


def blend_hex(c1: str, c2: str, t: float) -> str:
    r1, g1, b1 = hex_to_rgb(c1)
    r2, g2, b2 = hex_to_rgb(c2)
    return rgb_to_hex(
        int(r1 + (r2 - r1) * t),
        int(g1 + (g2 - g1) * t),
        int(b1 + (b2 - b1) * t),
    )


def ensure_contrast_on_cream(hex_color: str) -> str:
    """Darken very light brand colours so they remain legible on the cream 3D sphere."""
    c = "#" + hex_color.lstrip("#")
    while rel_luminance(c) > 0.40:
        c = darken_hex(c, 0.72)
        if c == "#000000":
            break
    return c


# ---------------------------------------------------------------------------
# Font engine: hmtx measurement & per-card fontTools subsetting
# ---------------------------------------------------------------------------

class FontManager:
    def __init__(self) -> None:
        self.fonts: dict[str, dict[str, Any]] = {}
        for key, path in FONT_FILES.items():
            tt = TTFont(str(path))
            upem = tt["head"].unitsPerEm
            cmap = tt.getBestCmap() or {}
            hmtx = tt["hmtx"].metrics
            self.fonts[key] = {
                "path": path,
                "upem": upem,
                "cmap": cmap,
                "hmtx": hmtx,
            }

    def measure_text(self, font_key: str, text: str, font_size: float) -> float:
        info = self.fonts[font_key]
        cmap = info["cmap"]
        hmtx = info["hmtx"]
        upem = info["upem"]
        space_adv = hmtx.get(cmap.get(32, "space"), (upem * 0.5, 0))[0]
        total = 0.0
        for ch in text:
            gname = cmap.get(ord(ch))
            if gname and gname in hmtx:
                total += hmtx[gname][0]
            else:
                total += space_adv
        return total * font_size / upem

    def wrap_text(self, font_key: str, text: str, font_size: float, max_width: float, max_lines: int = 2) -> list[str]:
        words = text.split()
        if not words:
            return []
        lines: list[str] = []
        cur = words[0]
        for w in words[1:]:
            candidate = f"{cur} {w}"
            if self.measure_text(font_key, candidate, font_size) <= max_width:
                cur = candidate
            else:
                lines.append(cur)
                cur = w
                if len(lines) >= max_lines:
                    break
        if len(lines) < max_lines:
            lines.append(cur)
        elif cur and lines:
            # Ellipsize last line if overflowed
            last = lines[-1]
            rem = " ".join([last, cur]) if len(words) > 1 else last
            if self.measure_text(font_key, rem, font_size) > max_width:
                lines[-1] = self.truncate_text(font_key, last, font_size, max_width)
        if len(lines) == max_lines:
            lines[-1] = self.truncate_text(font_key, lines[-1], font_size, max_width)
        return lines

    def truncate_text(self, font_key: str, text: str, font_size: float, max_width: float) -> str:
        if self.measure_text(font_key, text, font_size) <= max_width:
            return text
        ell = "..."
        t = text
        while t and self.measure_text(font_key, t + ell, font_size) > max_width:
            t = t[:-1]
        return t.rstrip() + ell

    def subset_woff_b64(self, font_key: str, chars: set[str]) -> str:
        path = self.fonts[font_key]["path"]
        unicodes = sorted({ord(c) for c in chars if ord(c) >= 32} | {0x20})
        font = TTFont(str(path))
        options = ft_subset.Options(
            flavor="woff",
            layout_features=["*"],
            desubroutinize=False,
            hinting=True,
        )
        subsetter = ft_subset.Subsetter(options=options)
        subsetter.populate(unicodes=unicodes)
        subsetter.subset(font)
        buf = io.BytesIO()
        font.save(buf)
        return base64.b64encode(buf.getvalue()).decode("ascii")


# ---------------------------------------------------------------------------
# SVG Builder with automatic per-card character tracking & XML escaping
# ---------------------------------------------------------------------------

def esc(val: Any) -> str:
    return xml_escape(str(val), {'"': "&quot;", "'": "&apos;"})


class SvgCard:
    def __init__(self, width: int, height: int, fonts: FontManager, *, transparent_outer: bool = False) -> None:
        self.width = width
        self.height = height
        self.fonts = fonts
        self.transparent_outer = transparent_outer
        self.used_chars: dict[str, set[str]] = {}
        self.defs: list[str] = []
        self.styles: list[str] = []
        self.body: list[str] = []

    def track(self, font_key: str, text: str) -> None:
        self.used_chars.setdefault(font_key, set()).update(text)

    def text(
        self,
        x: float,
        y: float,
        content: str,
        *,
        font_key: str = "fragment-400",
        size: float = 14,
        fill: str = TEXT,
        anchor: str = "start",
        cls: str = "",
        extra: str = "",
    ) -> str:
        self.track(font_key, content)
        family, weight = FONT_CSS_META[font_key]
        c_attr = f' class="{esc(cls)}"' if cls else ""
        a_attr = f' text-anchor="{anchor}"' if anchor != "start" else ""
        e_attr = f" {extra.strip()}" if extra.strip() else ""
        return (
            f'<text x="{x:.1f}" y="{y:.1f}" font-family="\'{family}\', sans-serif" '
            f'font-weight="{weight}" font-size="{size:.1f}" fill="{fill}"{a_attr}{c_attr}{e_attr}>'
            f"{esc(content)}</text>"
        )

    def add_def(self, snippet: str) -> None:
        self.defs.append(snippet)

    def add_style(self, css: str) -> None:
        self.styles.append(css)

    def add(self, snippet: str) -> None:
        self.body.append(snippet)

    def render(self) -> str:
        font_faces: list[str] = []
        for fkey, chars in sorted(self.used_chars.items()):
            if not chars:
                continue
            b64 = self.fonts.subset_woff_b64(fkey, chars)
            family, weight = FONT_CSS_META[fkey]
            font_faces.append(
                f"@font-face {{ font-family: '{family}'; font-weight: {weight}; font-style: normal; "
                f"src: url('data:font/woff;base64,{b64}') format('woff'); }}"
            )

        reduced_css = (
            "@media (prefers-reduced-motion: reduce) { "
            "*, *::before, *::after { animation: none !important; transition: none !important; } "
            ".rm-show { opacity: 1 !important; transform: none !important; } "
            ".rm-unclip { clip-path: none !important; } "
            ".rm-hide { opacity: 0 !important; display: none !important; } "
            "}"
        )

        style_blocks = "\n".join(font_faces + (self.styles if not STATIC_MODE else []) + [reduced_css])
        defs_xml = "\n".join(self.defs)

        shell = ""
        if not self.transparent_outer:
            shell = (
                f'<rect x="0.75" y="0.75" width="{self.width - 1.5}" height="{self.height - 1.5}" '
                f'rx="18" ry="18" fill="{BG}" stroke="{BORDER}" stroke-width="1.5"/>'
            )

        body_xml = "\n".join(self.body)
        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.width}" height="{self.height}" '
            f'viewBox="0 0 {self.width} {self.height}" role="img">\n'
            f"<defs>\n{defs_xml}\n<style>\n{style_blocks}\n</style>\n</defs>\n"
            f"{shell}\n"
            f"{body_xml}\n"
            f"</svg>\n"
        )


# ---------------------------------------------------------------------------
# GitHub Data Fetching, Scraping & Sample Fallback
# ---------------------------------------------------------------------------

def http_request(url: str, *, headers: dict[str, str] | None = None, data: bytes | None = None, timeout: int = 12) -> bytes:
    req = urllib.request.Request(url, data=data, headers=headers or {})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def compute_streaks(days: list[dict[str, Any]]) -> dict[str, Any]:
    if not days:
        return {
            "total": 0,
            "total_range": "N/A",
            "current": 0,
            "current_range": "No active streak",
            "longest": 0,
            "longest_range": "N/A",
        }

    def fmt_date(s: str) -> str:
        d = dt.date.fromisoformat(s)
        return d.strftime("%b %d, %Y")

    def fmt_short(s: str) -> str:
        d = dt.date.fromisoformat(s)
        return d.strftime("%b %d")

    total = sum(d["count"] for d in days)
    total_range = f"{fmt_date(days[0]['date'])} - {fmt_date(days[-1]['date'])}"

    # Longest streak
    best_len = 0
    best_start = days[0]["date"]
    best_end = days[0]["date"]
    cur_len = 0
    cur_start = days[0]["date"]
    for d in days:
        if d["count"] > 0:
            if cur_len == 0:
                cur_start = d["date"]
            cur_len += 1
            if cur_len >= best_len:
                best_len = cur_len
                best_start = cur_start
                best_end = d["date"]
        else:
            cur_len = 0

    longest_range = f"{fmt_short(best_start)} - {fmt_short(best_end)}" if best_len > 0 else "No streak"

    # Current streak (allow today to be 0 if yesterday > 0)
    idx = len(days) - 1
    if idx >= 0 and days[idx]["count"] == 0:
        idx -= 1
    c_len = 0
    c_end = days[idx]["date"] if idx >= 0 else days[-1]["date"]
    c_start = c_end
    while idx >= 0 and days[idx]["count"] > 0:
        c_start = days[idx]["date"]
        c_len += 1
        idx -= 1

    current_range = f"{fmt_short(c_start)} - {fmt_short(c_end)}" if c_len > 0 else "Start today"
    return {
        "total": total,
        "total_range": total_range,
        "current": c_len,
        "current_range": current_range,
        "longest": best_len,
        "longest_range": longest_range,
    }


def heat_level(count: int, max_count: int) -> int:
    if count <= 0:
        return 0
    ratio = count / max(max_count, 1)
    if ratio <= 0.18:
        return 1
    if ratio <= 0.36:
        return 2
    if ratio <= 0.58:
        return 3
    if ratio <= 0.80:
        return 4
    return 5


def build_sample_data(config: dict[str, Any]) -> dict[str, Any]:
    rng = random.Random(42)
    today = dt.date(2026, 12, 1)
    # Align 53 weeks ending on the Saturday of today's week or today
    days_back = 52 * 7 + (today.weekday() + 1) % 7
    start = today - dt.timedelta(days=days_back)

    days: list[dict[str, Any]] = []
    cur = start
    while cur <= today:
        w = (cur - start).days // 7
        wd = (cur.weekday() + 1) % 7  # 0=Sun..6=Sat
        # Seasonal wave + weekend dip + occasional intense sprint days
        wave = 0.5 + 0.45 * math.sin(w * 0.24) + 0.25 * math.cos(w * 0.11)
        base = rng.random() * 7 * wave
        if wd in (0, 6):
            base *= 0.55
        if rng.random() < 0.16 and (today - cur).days > 18:
            count = 0
        else:
            count = max(0, int(round(base)))
        if rng.random() < 0.04:
            count += rng.randint(10, 19)
        days.append({
            "date": cur.isoformat(),
            "count": count,
            "weekday": wd,
        })
        cur += dt.timedelta(days=1)

    # Ensure a crisp active streak at the end (18 days) and a distinct peak
    for d in days[-18:]:
        if d["count"] == 0:
            d["count"] = rng.randint(3, 9)
    days[-46]["count"] = 28

    max_count = max(d["count"] for d in days)
    for d in days:
        d["level"] = heat_level(d["count"], max_count)

    # Group into 53 weeks of 7 days
    weeks: list[list[dict[str, Any] | None]] = []
    week: list[dict[str, Any] | None] = [None] * 7
    for d in days:
        wd = d["weekday"]
        week[wd] = d
        if wd == 6:
            weeks.append(week)
            week = [None] * 7
    if any(x is not None for x in week):
        weeks.append(week)
    weeks = weeks[-53:]

    streaks = compute_streaks(days)
    busiest = max(days, key=lambda x: x["count"])

    return {
        "is_sample": True,
        "username": config.get("username", "USERNAME"),
        "followers": 184,
        "stars": 431,
        "repos": 24,
        "contributed_to": 14,
        "commits": 1428,
        "prs": 124,
        "issues": 12,
        "years": 3.1,
        "languages": [
            {"name": "TypeScript", "bytes": 482000, "pct": 36.4, "color": TANGERINE},
            {"name": "Python", "bytes": 348000, "pct": 26.3, "color": BUTTER},
            {"name": "Go", "bytes": 235000, "pct": 17.8, "color": SAGE},
            {"name": "Rust", "bytes": 136000, "pct": 10.3, "color": BLUSH},
            {"name": "CSS", "bytes": 72000, "pct": 5.4, "color": "#E07A5F"},
            {"name": "Other", "bytes": 50000, "pct": 3.8, "color": MUTED},
        ],
        "weeks": weeks,
        "days": days,
        "streaks": streaks,
        "busiest": busiest,
        "achievements": [
            {"name": "Pull Shark", "tier": 3, "key": "pull_shark"},
            {"name": "Quickdraw", "tier": 1, "key": "quickdraw"},
            {"name": "YOLO", "tier": 1, "key": "yolo"},
            {"name": "Pair Extraordinaire", "tier": 2, "key": "pair"},
            {"name": "Starstruck", "tier": 2, "key": "starstruck"},
            {"name": "Galaxy Brain", "tier": 2, "key": "galaxy_brain"},
        ],
    }


def fetch_github_data(config: dict[str, Any]) -> dict[str, Any]:
    username = config.get("username", "USERNAME")
    token = os.environ.get("GITHUB_TOKEN", "").strip()

    if not token or not username or username.upper() == "USERNAME":
        print("[render] Using clearly labelled sample data (set username & GITHUB_TOKEN for live GitHub metrics).")
        return build_sample_data(config)

    query = """
    query($login: String!) {
      user(login: $login) {
        name
        avatarUrl(size: 400)
        createdAt
        followers { totalCount }
        repositories(ownerAffiliations: OWNER, isFork: false, first: 100, orderBy: {field: STARGAZERS, direction: DESC}) {
          totalCount
          nodes {
            stargazerCount
            languages(first: 10, orderBy: {field: SIZE, direction: DESC}) {
              edges {
                size
                node { name color }
              }
            }
          }
        }
        repositoriesContributedTo(contributionTypes: [COMMIT, PULL_REQUEST, ISSUE, REPOSITORY]) {
          totalCount
        }
        contributionsCollection {
          totalCommitContributions
          restrictedContributionsCount
          totalPullRequestContributions
          totalIssueContributions
          contributionCalendar {
            totalContributions
            weeks {
              contributionDays {
                date
                contributionCount
                weekday
              }
            }
          }
        }
      }
    }
    """

    try:
        payload = json.dumps({"query": query, "variables": {"login": username}}).encode("utf-8")
        raw = http_request(
            "https://api.github.com/graphql",
            headers={
                "Authorization": f"Bearer {token}",
                "Content-Type": "application/json",
                "User-Agent": "profile-cards-renderer",
            },
            data=payload,
        )
        resp = json.loads(raw.decode("utf-8"))
        user = resp["data"]["user"]
        if not user:
            raise ValueError(f"User {username} not found")

        created_at = dt.datetime.fromisoformat(user["createdAt"].replace("Z", "+00:00"))
        years = max(0.1, (dt.datetime.now(dt.timezone.utc) - created_at).days / 365.25)

        repo_nodes = user["repositories"]["nodes"] or []
        stars = sum(n.get("stargazerCount", 0) for n in repo_nodes)

        lang_bytes: dict[str, int] = {}
        for repo in repo_nodes:
            for edge in (repo.get("languages") or {}).get("edges", []):
                lname = edge["node"]["name"]
                lang_bytes[lname] = lang_bytes.get(lname, 0) + edge["size"]

        total_bytes = sum(lang_bytes.values()) or 1
        sorted_langs = sorted(lang_bytes.items(), key=lambda kv: kv[1], reverse=True)
        palette = [TANGERINE, BUTTER, SAGE, BLUSH, "#E07A5F", MUTED]
        top_langs = []
        other_bytes = 0
        for idx, (lname, b) in enumerate(sorted_langs):
            if idx < 5:
                top_langs.append({
                    "name": lname,
                    "bytes": b,
                    "pct": round(100.0 * b / total_bytes, 1),
                    "color": palette[idx],
                })
            else:
                other_bytes += b
        if other_bytes > 0:
            top_langs.append({
                "name": "Other",
                "bytes": other_bytes,
                "pct": round(100.0 * other_bytes / total_bytes, 1),
                "color": palette[5],
            })
        if not top_langs:
            top_langs = [{"name": "Code", "bytes": 1, "pct": 100.0, "color": TANGERINE}]

        cal = user["contributionsCollection"]["contributionCalendar"]
        if cal.get("totalContributions", 0) == 0:
            print(
                f"[render] Warning: GitHub returned 0 contributions for {username}. "
                "If your GitHub profile is set to private ('Make profile private and hide activity'), "
                "disable that setting or add a GH_PAT secret (read:user, repo) to the workflow."
            )
        raw_weeks = cal["weeks"][-53:]
        days: list[dict[str, Any]] = []
        for w in raw_weeks:
            for d in w["contributionDays"]:
                days.append({
                    "date": d["date"],
                    "count": d["contributionCount"],
                    "weekday": d["weekday"],
                })
        max_count = max((d["count"] for d in days), default=1)
        for d in days:
            d["level"] = heat_level(d["count"], max_count)

        weeks: list[list[dict[str, Any] | None]] = []
        for w in raw_weeks:
            row: list[dict[str, Any] | None] = [None] * 7
            for d in w["contributionDays"]:
                match = next(x for x in days if x["date"] == d["date"])
                row[d["weekday"]] = match
            weeks.append(row)

        streaks = compute_streaks(days)
        busiest = max(days, key=lambda x: x["count"]) if days else {"date": "", "count": 0}
        cc = user["contributionsCollection"]
        commits = (cc["totalCommitContributions"] or 0) + (cc["restrictedContributionsCount"] or 0)

        achievements = scrape_achievements(username)
        return {
            "is_sample": False,
            "username": username,
            "avatar_url": user.get("avatarUrl"),
            "followers": user["followers"]["totalCount"],
            "stars": stars,
            "repos": user["repositories"]["totalCount"],
            "contributed_to": user["repositoriesContributedTo"]["totalCount"],
            "commits": commits,
            "prs": cc["totalPullRequestContributions"],
            "issues": cc["totalIssueContributions"],
            "years": round(years, 1),
            "languages": top_langs,
            "weeks": weeks,
            "days": days,
            "streaks": streaks,
            "busiest": busiest,
            "achievements": achievements,
        }
    except Exception as exc:
        print(f"[render] GitHub API fallback to sample data ({exc})")
        return build_sample_data(config)


def scrape_achievements(username: str) -> list[dict[str, Any]]:
    known = [
        ("Pull Shark", "pull_shark"),
        ("Quickdraw", "quickdraw"),
        ("YOLO", "yolo"),
        ("Pair Extraordinaire", "pair"),
        ("Starstruck", "starstruck"),
        ("Galaxy Brain", "galaxy_brain"),
        ("Arctic Code Vault Contributor", "arctic"),
        ("Heart On Your Sleeve", "heart"),
        ("Public Sponsor", "sponsor"),
    ]
    try:
        raw = http_request(
            f"https://github.com/{username}?tab=achievements",
            headers={"User-Agent": "Mozilla/5.0 (compatible; ProfileCardBot/1.0)"},
        ).decode("utf-8", errors="ignore")
        found: list[dict[str, Any]] = []
        for title, key in known:
            # Look for achievement card alt/title + optional x2/x3 tier badge nearby
            pattern = re.compile(rf"Achievement:\s*{re.escape(title)}.*?(?:x(\d+))?", re.IGNORECASE | re.DOTALL)
            m = pattern.search(raw)
            if m or title.lower() in raw.lower():
                tier = 1
                if m and m.group(1):
                    tier = int(m.group(1))
                else:
                    # Check nearby tier span
                    idx = raw.lower().find(title.lower())
                    snippet = raw[max(0, idx - 120): idx + 280]
                    tm = re.search(r">x(\d+)<", snippet)
                    if tm:
                        tier = int(tm.group(1))
                found.append({"name": title.replace(" Contributor", ""), "tier": tier, "key": key})
        if found:
            return found[:6]
    except Exception:
        pass
    return build_sample_data({"username": username})["achievements"]


def build_sample_avatar() -> Image.Image:
    """Create a rich, warm geometric portrait placeholder when offline or using sample username."""
    size = 256
    img = Image.new("RGBA", (size, size), (21, 23, 27, 255))
    draw = ImageDraw.Draw(img)

    # Warm radial glow layers
    for r, col in [
        (124, (36, 30, 26, 255)),
        (98, (72, 46, 28, 255)),
        (74, (140, 78, 36, 255)),
        (54, (255, 138, 61, 255)),
    ]:
        draw.ellipse((128 - r, 118 - r, 128 + r, 118 + r), fill=col)

    # Accent arcs & geometric sun/hills
    draw.pieslice((-20, 132, 276, 340), 180, 360, fill=(28, 30, 34, 255))
    draw.ellipse((88, 52, 168, 132), fill=(255, 212, 92, 255))
    # Stylized developer head & shoulders silhouette
    draw.ellipse((98, 66, 158, 126), fill=(15, 16, 18, 255))
    draw.pieslice((56, 136, 200, 276), 180, 360, fill=(15, 16, 18, 255))
    # Sage & blush geometric details
    draw.polygon([(36, 210), (96, 168), (156, 224), (36, 240)], fill=(143, 214, 148, 215))
    draw.polygon([(148, 228), (206, 174), (242, 236)], fill=(255, 158, 177, 215))
    draw.ellipse((166, 46, 184, 64), fill=(243, 238, 230, 230))
    return img


def load_avatar_and_tiles(username: str, avatar_url: str | None) -> tuple[str, list[dict[str, Any]]]:
    img: Image.Image | None = None
    if username and username.upper() != "USERNAME":
        url = avatar_url or f"https://avatars.githubusercontent.com/{username}?s=400"
        try:
            raw = http_request(url, headers={"User-Agent": "profile-cards-renderer"})
            img = Image.open(io.BytesIO(raw)).convert("RGBA").resize((256, 256), Image.Resampling.LANCZOS)
        except Exception as exc:
            print(f"[render] Avatar fetch fallback to sample avatar ({exc})")
    if img is None:
        img = build_sample_avatar()

    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    avatar_b64 = "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode("ascii")

    # Sample ~450 colour tiles inside circular avatar (24x24 grid masked to circle r <= 11.88 -> ~444 tiles)
    grid_n = 24
    small = img.resize((grid_n, grid_n), Image.Resampling.BOX).convert("RGB")
    rng = random.Random(1337)
    tiles: list[dict[str, Any]] = []
    center = (grid_n - 1) / 2.0
    for gy in range(grid_n):
        for gx in range(grid_n):
            dx_c = gx - center
            dy_c = gy - center
            if dx_c * dx_c + dy_c * dy_c <= 11.92 * 11.92:
                r, g, b = small.getpixel((gx, gy))
                angle = rng.uniform(0, 2 * math.pi)
                dist = rng.uniform(52, 138)
                tiles.append({
                    "gx": gx,
                    "gy": gy,
                    "color": rgb_to_hex(r, g, b),
                    "dx": round(math.cos(angle) * dist, 1),
                    "dy": round(math.sin(angle) * dist, 1),
                    "rot": rng.randint(-190, 190),
                    "delay": round(rng.uniform(0.0, 0.75), 3),
                })
    return avatar_b64, tiles


# ---------------------------------------------------------------------------
# Icon Helper
# ---------------------------------------------------------------------------

def render_icon(icons: dict[str, Any], slug: str, x: float, y: float, size: float, fill: str) -> str:
    info = icons.get(slug)
    if not info:
        # Fallback geometric diamond
        r = size / 2
        return f'<polygon points="{x+r},{y} {x+size},{y+r} {x+r},{y+size} {x},{y+r}" fill="{fill}"/>'
    scale = size / 24.0
    return (
        f'<g transform="translate({x:.2f},{y:.2f}) scale({scale:.4f})">'
        f'<path d="{esc(info["path"])}" fill="{fill}"/></g>'
    )


# ---------------------------------------------------------------------------
# Card 01: Header (1280 x 360)
# ---------------------------------------------------------------------------

def render_header(
    config: dict[str, Any],
    data: dict[str, Any],
    icons: dict[str, Any],
    fonts: FontManager,
    avatar_b64: str,
    tiles: list[dict[str, Any]],
) -> str:
    card = SvgCard(1280, 360, fonts)
    cx, cy = 205, 180
    av_r = 86

    card.add_def(
        f'<clipPath id="av-clip"><circle cx="{cx}" cy="{cy}" r="{av_r}"/></clipPath>'
        f'<linearGradient id="ring-grad" x1="0%" y1="0%" x2="100%" y2="100%">'
        f'<stop offset="0%" stop-color="{TANGERINE}"/>'
        f'<stop offset="50%" stop-color="{BUTTER}"/>'
        f'<stop offset="100%" stop-color="{SAGE}"/>'
        f'</linearGradient>'
        f'<linearGradient id="scan-grad" x1="0%" y1="0%" x2="100%" y2="0%">'
        f'<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'<stop offset="50%" stop-color="{BUTTER}" stop-opacity="0.55"/>'
        f'<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'</linearGradient>'
        f'<radialGradient id="hdr-glow" cx="16%" cy="50%" r="36%">'
        f'<stop offset="0%" stop-color="{TANGERINE}" stop-opacity="0.16"/>'
        f'<stop offset="100%" stop-color="{TANGERINE}" stop-opacity="0"/>'
        f'</radialGradient>'
    )

    if not STATIC_MODE:
        card.add_style(f"""
        @keyframes ring-spin {{ to {{ transform: rotate(360deg); }} }}
        .ring-spin {{ transform-origin: {cx}px {cy}px; animation: ring-spin 10s linear infinite; }}
        @keyframes tile-cycle {{
          0% {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }}
          10% {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          17% {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          24% {{ opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          78% {{ opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          84% {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
          94%, 100% {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }}
        }}
        .av-tile {{
          transform-box: fill-box;
          transform-origin: center;
          animation: tile-cycle 14s cubic-bezier(.22,.8,.36,1) infinite;
          animation-delay: var(--d);
        }}
        @keyframes photo-cycle {{
          0%, 16% {{ opacity: 0; }}
          24%, 78% {{ opacity: 1; }}
          85%, 100% {{ opacity: 0; }}
        }}
        .av-photo {{ animation: photo-cycle 14s ease-in-out infinite; }}
        @keyframes scan-sweep {{
          0%, 26% {{ transform: translateX(-220px) skewX(-18deg); opacity: 0; }}
          28% {{ opacity: 0.9; }}
          44% {{ transform: translateX(220px) skewX(-18deg); opacity: 0.9; }}
          47%, 100% {{ transform: translateX(220px) skewX(-18deg); opacity: 0; }}
        }}
        .av-scan {{ animation: scan-sweep 14s ease-in-out infinite; }}
        @keyframes cursor-blink {{ 0%, 49% {{ opacity: 1; }} 50%, 100% {{ opacity: 0; }} }}
        .t-cursor {{ animation: cursor-blink 0.9s steps(1) infinite; }}
        @keyframes pulse-dot {{ 0%, 100% {{ opacity: 1; transform: scale(1); }} 50% {{ opacity: 0.55; transform: scale(1.25); }} }}
        .status-dot {{ transform-box: fill-box; transform-origin: center; animation: pulse-dot 2.2s ease-in-out infinite; }}
        """)

    # Ambient glow
    card.add(f'<rect x="1" y="1" width="1278" height="358" rx="18" fill="url(#hdr-glow)"/>')

    # Orbit dashed circle + 8 orbiting tech icons
    orbit_r = 148
    card.add(
        f'<circle cx="{cx}" cy="{cy}" r="{orbit_r}" fill="none" stroke="{BORDER}" '
        f'stroke-width="1.5" stroke-dasharray="5 6"/>'
    )
    orbit_slugs = config.get("header_orbit_icons", [])[:8]
    orbit_g: list[str] = []
    for idx, slug in enumerate(orbit_slugs):
        ang = -math.pi / 2 + (2 * math.pi * idx / max(len(orbit_slugs), 1))
        ix = cx + orbit_r * math.cos(ang)
        iy = cy + orbit_r * math.sin(ang)
        info = icons.get(slug, {"hex": "F3EEE6"})
        col = "#" + info["hex"]
        while rel_luminance(col) < 0.25:
            col = blend_hex(col, TEXT, 0.35)
        counter = (
            f'<animateTransform attributeName="transform" type="rotate" from="0 {ix:.1f} {iy:.1f}" '
            f'to="-360 {ix:.1f} {iy:.1f}" dur="26s" repeatCount="indefinite"/>'
            if not STATIC_MODE else ""
        )
        orbit_g.append(
            f'<g>'
            f'{counter}'
            f'<circle cx="{ix:.1f}" cy="{iy:.1f}" r="14" fill="{SURFACE_2}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'{render_icon(icons, slug, ix - 8, iy - 8, 16, col)}'
            f'</g>'
        )
    orbit_anim = (
        f'<animateTransform attributeName="transform" type="rotate" from="0 {cx} {cy}" '
        f'to="360 {cx} {cy}" dur="26s" repeatCount="indefinite"/>'
        if not STATIC_MODE else ""
    )
    card.add(f'<g>{orbit_anim}{"".join(orbit_g)}</g>')

    # 52-bar weekly contribution halo
    weeks = data["weeks"][:52]
    halo_bars: list[str] = []
    for wi in range(52):
        w = weeks[wi] if wi < len(weeks) else []
        wsum = sum(d["count"] for d in w if d)
        lvl = 0 if wsum == 0 else min(5, 1 + int(wsum / 12))
        bar_h = 6 + lvl * 4.2
        deg = (360.0 / 52.0) * wi
        halo_bars.append(
            f'<rect x="{cx - 1.8:.1f}" y="{cy - 108 - bar_h:.1f}" width="3.6" height="{bar_h:.1f}" '
            f'rx="1.8" fill="{HEAT[lvl]}" transform="rotate({deg:.2f} {cx} {cy})"/>'
        )
    card.add(f'<g opacity="0.95">{"".join(halo_bars)}</g>')

    # Spinning gradient ring around avatar
    card.add(
        f'<circle cx="{cx}" cy="{cy}" r="{av_r + 7}" fill="none" stroke="url(#ring-grad)" '
        f'stroke-width="3.5" stroke-dasharray="180 28 80 24" class="ring-spin"/>'
    )
    card.add(f'<circle cx="{cx}" cy="{cy}" r="{av_r + 1}" fill="{SURFACE}"/>')

    # Avatar photo + ~450 colour tiles + scan sweep inside clipPath
    av_x0 = cx - av_r
    av_y0 = cy - av_r
    tile_step = (2 * av_r) / 24.0
    tile_elems: list[str] = []
    if not STATIC_MODE:
        for t in tiles:
            tx = av_x0 + t["gx"] * tile_step
            ty = av_y0 + t["gy"] * tile_step
            tile_elems.append(
                f'<rect x="{tx:.2f}" y="{ty:.2f}" width="{tile_step + 0.5:.2f}" height="{tile_step + 0.5:.2f}" '
                f'rx="1.4" fill="{t["color"]}" class="av-tile" '
                f'style="--dx:{t["dx"]}px;--dy:{t["dy"]}px;--r:{t["rot"]}deg;--d:{t["delay"]}s"/>'
            )

    photo_cls = "av-photo rm-show" if not STATIC_MODE else ""
    scan_el = (
        f'<rect x="{cx - 34}" y="{av_y0 - 10}" width="68" height="{av_r * 2 + 20}" '
        f'fill="url(#scan-grad)" class="av-scan rm-hide"/>'
        if not STATIC_MODE else ""
    )
    card.add(
        f'<g clip-path="url(#av-clip)">'
        f'<image href="{avatar_b64}" x="{av_x0}" y="{av_y0}" width="{av_r * 2}" height="{av_r * 2}" class="{photo_cls}"/>'
        f'<g class="rm-hide">{"".join(tile_elems)}</g>'
        f'{scan_el}'
        f'</g>'
    )

    # Small status bubble at bottom-right of avatar
    status_txt = config.get("status", "building")
    st_w = max(84, fonts.measure_text("fragment-400", status_txt, 12.5) + 34)
    st_x = cx + av_r - st_w + 18
    st_y = cy + av_r - 22
    card.add(
        f'<rect x="{st_x:.1f}" y="{st_y:.1f}" width="{st_w:.1f}" height="26" rx="13" '
        f'fill="{SURFACE}" stroke="{BORDER}" stroke-width="1.5"/>'
        f'<circle cx="{st_x + 14:.1f}" cy="{st_y + 13:.1f}" r="4.5" fill="{SAGE}" class="status-dot"/>'
        + card.text(st_x + 25, st_y + 17.5, status_txt, font_key="fragment-400", size=12.5, fill=TEXT)
    )

    # Right Zone: Terminal prompt, Name (70px), Typewriter roles, Info lines, 4 stat blocks
    rx = 416
    card.add(card.text(rx, 54, "~/github $ whoami", font_key="fragment-400", size=15, fill=MUTED))
    if data.get("is_sample"):
        badge_x = 1126
        card.add(
            f'<rect x="{badge_x}" y="35" width="112" height="24" rx="12" fill="#231B14" stroke="{TANGERINE}" stroke-width="1"/>'
            + card.text(badge_x + 56, 51, "SAMPLE DATA", font_key="fragment-400", size=11, fill=TANGERINE, anchor="middle")
        )

    # Name at 70px (scale down only if wider than 810px)
    name = config.get("name", "Your Name")
    name_size = 70.0
    while name_size > 44 and fonts.measure_text("bricolage-800", name, name_size) > 815:
        name_size -= 2.0
    card.add(card.text(rx, 124, name, font_key="bricolage-800", size=name_size, fill=TEXT))

    # Monospace typewriter cycling 4 roles with tangerine block cursor
    roles = (config.get("roles") or ["Software Engineer"])[:4]
    while len(roles) < 4:
        roles.append(roles[0])

    role_y = 160
    role_fs = 18.0
    if STATIC_MODE:
        r0 = roles[0]
        rw = fonts.measure_text("fragment-400", r0, role_fs)
        card.add(card.text(rx, role_y, r0, font_key="fragment-400", size=role_fs, fill=TANGERINE))
        card.add(f'<rect x="{rx + rw + 4:.1f}" y="{role_y - 15}" width="10" height="19" rx="2" fill="{TANGERINE}"/>')
    else:
        total_dur = 16.0
        slice_dur = total_dur / 4.0
        cursor_cx: list[str] = []
        cursor_op: list[str] = []
        role_clips: list[tuple[int, str, float, list[str]]] = []

        for idx, role in enumerate(roles):
            rw = fonts.measure_text("fragment-400", role, role_fs)
            nchars = max(1, len(role))
            char_w = rw / nchars
            steps_w: list[str] = []
            for f in range(160):
                sec = f * 0.1
                local = sec - idx * slice_dur
                if 0 <= local < slice_dur:
                    if local < 1.3:
                        ch = int((local / 1.3) * nchars)
                    elif local < 3.0:
                        ch = nchars
                    elif local < 3.8:
                        ch = int((1.0 - (local - 3.0) / 0.8) * nchars)
                    else:
                        ch = 0
                    steps_w.append(f"{ch * char_w:.1f}")
                else:
                    steps_w.append("0")
            role_clips.append((idx, role, rw, steps_w))

        for f in range(160):
            active_w = 0.0
            active = False
            for idx, _, _, steps_w in role_clips:
                w_v = float(steps_w[f])
                sec = f * 0.1
                if idx * slice_dur <= sec < (idx + 1) * slice_dur:
                    active_w = w_v
                    active = (sec - idx * slice_dur) < 3.9
                    break
            cursor_cx.append(f"{rx + active_w + 3:.1f}")
            cursor_op.append("1" if active else "0")

        for idx, role, rw, steps_w in role_clips:
            clip_id = f"role-clip-{idx}"
            card.add_def(
                f'<clipPath id="{clip_id}"><rect x="{rx}" y="{role_y - 20}" width="{rw:.1f}" height="28">'
                f'<animate attributeName="width" dur="{total_dur}s" repeatCount="indefinite" calcMode="discrete" '
                f'values="{";".join(steps_w)}"/>'
                f'</rect></clipPath>'
            )
            r_cls = "rm-show rm-unclip" if idx == 0 else "rm-hide"
            card.add(
                f'<g clip-path="url(#{clip_id})" class="{r_cls}">'
                + card.text(rx, role_y, role, font_key="fragment-400", size=role_fs, fill=TANGERINE)
                + "</g>"
            )

        card.add(
            f'<g class="rm-hide">'
            f'<animate attributeName="opacity" dur="{total_dur}s" repeatCount="indefinite" calcMode="discrete" values="{";".join(cursor_op)}"/>'
            f'<rect x="{rx + 3:.1f}" y="{role_y - 15}" width="10" height="19" rx="2" fill="{TANGERINE}" class="t-cursor">'
            f'<animate attributeName="x" dur="{total_dur}s" repeatCount="indefinite" calcMode="discrete" values="{";".join(cursor_cx)}"/>'
            f'</rect></g>'
        )

    # Drawn small icons for Location, College, Learning
    loc = config.get("location", "Earth")
    col = config.get("college", "University")
    lrn = config.get("learning", "Distributed Systems")
    loc_trunc = fonts.truncate_text("fragment-400", loc, 14, 210)
    col_trunc = fonts.truncate_text("fragment-400", col, 14, 540)
    lrn_trunc = fonts.truncate_text("fragment-400", f"Learning: {lrn}", 14, 790)

    y_info1 = 204
    # Pin icon
    card.add(
        f'<g transform="translate({rx},{y_info1 - 13})">'
        f'<path d="M8 1C5.2 1 3 3.2 3 6c0 3.8 5 9 5 9s5-5.2 5-9c0-2.8-2.2-5-5-5zm0 6.8a1.8 1.8 0 1 1 0-3.6 1.8 1.8 0 0 1 0 3.6z" fill="{TANGERINE}"/>'
        f'</g>'
        + card.text(rx + 22, y_info1, loc_trunc, font_key="fragment-400", size=14, fill=TEXT)
    )
    col_x = rx + 26 + fonts.measure_text("fragment-400", loc_trunc, 14) + 26
    # Graduation cap icon
    card.add(
        f'<g transform="translate({col_x:.1f},{y_info1 - 13})">'
        f'<path d="M8 2L1 5.5 8 9l5.5-2.75V11H15V5.5L8 2zM3.5 8.5V12c0 1.4 2 2.5 4.5 2.5s4.5-1.1 4.5-2.5V8.5L8 10.75 3.5 8.5z" fill="{BUTTER}"/>'
        f'</g>'
        + card.text(col_x + 22, y_info1, col_trunc, font_key="fragment-400", size=14, fill=TEXT)
    )

    y_info2 = 234
    # Spark/learning icon
    card.add(
        f'<g transform="translate({rx},{y_info2 - 13})">'
        f'<path d="M8 1l1.8 4.2L14 7l-4.2 1.8L8 13l-1.8-4.2L2 7l4.2-1.8L8 1z" fill="{SAGE}"/>'
        f'</g>'
        + card.text(rx + 22, y_info2, lrn_trunc, font_key="fragment-400", size=14, fill=MUTED)
    )

    # 4 Stat Pills at bottom right
    stat_items = [
        ("FOLLOWERS", f"{data['followers']:,}", TANGERINE),
        ("STARS", f"{data['stars']:,}", BUTTER),
        ("REPOS", f"{data['repos']:,}", SAGE),
        ("YEAR CONTRIBS", f"{data['streaks']['total']:,}", BLUSH),
    ]
    pill_w = 192
    pill_gap = 16
    py = 264
    for i, (label, val, acc) in enumerate(stat_items):
        px = rx + i * (pill_w + pill_gap)
        card.add(
            f'<rect x="{px}" y="{py}" width="{pill_w}" height="62" rx="12" fill="{SURFACE}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<rect x="{px}" y="{py + 12}" width="3.5" height="38" rx="1.75" fill="{acc}"/>'
            + card.text(px + 18, py + 31, val, font_key="bricolage-700", size=24, fill=TEXT)
            + card.text(px + 18, py + 50, label, font_key="fragment-400", size=11, fill=MUTED)
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 02: About Chat App (1280 x 560)
# ---------------------------------------------------------------------------

def render_about_chat(config: dict[str, Any], fonts: FontManager, avatar_b64: str) -> str:
    qa = (config.get("about_qa") or [])[:8]
    # Pre-measure all bubbles so card height fits cleanly
    rows_meta: list[dict[str, Any]] = []
    cur_y = 86
    for idx, item in enumerate(qa):
        side = item.get("side", "left" if idx % 2 == 0 else "right")
        lines = fonts.wrap_text("bricolage-500", item["text"], 15.5, 680, max_lines=2)
        tw = max(fonts.measure_text("bricolage-500", ln, 15.5) for ln in lines)
        bw = max(140, tw + 38)
        bh = 36 + (len(lines) - 1) * 20
        rows_meta.append({
            "idx": idx,
            "side": side,
            "lines": lines,
            "w": bw,
            "h": bh,
            "y": cur_y,
        })
        cur_y += bh + 14

    card_h = max(520, cur_y + 18)
    card = SvgCard(1280, card_h, fonts)

    card.add_def('<clipPath id="mini-av-clip"><circle cx="48" cy="34" r="18"/></clipPath>')

    if not STATIC_MODE:
        card.add_style("""
        @keyframes dot-bounce {
          0%, 60%, 100% { transform: translateY(0); opacity: 0.45; }
          30% { transform: translateY(-4px); opacity: 1; }
        }
        .tdot-1 { animation: dot-bounce 1s ease-in-out infinite 0s; }
        .tdot-2 { animation: dot-bounce 1s ease-in-out infinite 0.16s; }
        .tdot-3 { animation: dot-bounce 1s ease-in-out infinite 0.32s; }
        """)

    # Header bar
    card.add(
        f'<path d="M18 1 H1262 A17 17 0 0 1 1279 18 V68 H1 V18 A17 17 0 0 1 18 1 Z" fill="{SURFACE}"/>'
        f'<line x1="1" y1="68" x2="1279" y2="68" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<g clip-path="url(#mini-av-clip)">'
        f'<image href="{avatar_b64}" x="30" y="16" width="36" height="36"/>'
        f'</g>'
        f'<circle cx="48" cy="34" r="18.5" fill="none" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<circle cx="61" cy="46" r="5.5" fill="{SAGE}" stroke="{SURFACE}" stroke-width="2"/>'
        + card.text(78, 32, config.get("name", "Your Name"), font_key="bricolage-700", size=17, fill=TEXT)
        + card.text(78, 51, "online · usually replies in a commit", font_key="fragment-400", size=12.5, fill=SAGE)
        + card.text(1240, 40, "#about-me", font_key="fragment-400", size=13, fill=MUTED, anchor="end")
    )

    # 8 alternating bubbles + typing indicators on 22s loop
    loop_dur = 22.0
    for m in rows_meta:
        i = m["idx"]
        is_left = m["side"] == "left"
        bx = 40 if is_left else (1240 - m["w"])
        by = m["y"]
        bg_col = SURFACE_2 if is_left else TANGERINE
        stroke_col = BORDER if is_left else TANGERINE
        txt_col = TEXT if is_left else BG

        # Timing percentages across 22s loop:
        # Typing starts at i * 9.5%, holds until (i * 9.5 + 4.5)%, bubble appears at (i * 9.5 + 4.5)%
        t_type_start = (i * 2.0) / loop_dur
        t_msg_in = (i * 2.0 + 1.05) / loop_dur
        t_fade_out = 0.90
        t_reset = 0.95

        if not STATIC_MODE:
            # Typing pill on same side
            tx = 40 if is_left else (1240 - 68)
            dot_col = MUTED if is_left else BG
            card.add(
                f'<g opacity="0" class="rm-hide">'
                f'<animate attributeName="opacity" dur="{loop_dur}s" repeatCount="indefinite" '
                f'keyTimes="0;{max(0.001, t_type_start - 0.005):.4f};{t_type_start + 0.005:.4f};{t_msg_in - 0.005:.4f};{t_msg_in + 0.005:.4f};1" '
                f'values="0;0;1;1;0;0"/>'
                f'<rect x="{tx}" y="{by}" width="68" height="36" rx="16" fill="{bg_col}" stroke="{stroke_col}" stroke-width="1"/>'
                f'<circle cx="{tx + 21}" cy="{by + 18}" r="3.5" fill="{dot_col}" class="tdot-1"/>'
                f'<circle cx="{tx + 34}" cy="{by + 18}" r="3.5" fill="{dot_col}" class="tdot-2"/>'
                f'<circle cx="{tx + 47}" cy="{by + 18}" r="3.5" fill="{dot_col}" class="tdot-3"/>'
                f'</g>'
            )

        bubble_anim = ""
        if not STATIC_MODE:
            bubble_anim = (
                f'<animate attributeName="opacity" dur="{loop_dur}s" repeatCount="indefinite" '
                f'keyTimes="0;{t_msg_in:.4f};{min(0.89, t_msg_in + 0.025):.4f};{t_fade_out:.4f};{t_reset:.4f};1" '
                f'values="0;0;1;1;0;0"/>'
            )

        lines_xml = []
        for li, line in enumerate(m["lines"]):
            ly = by + 23 + li * 20
            lines_xml.append(card.text(bx + 19, ly, line, font_key="bricolage-500", size=15.5, fill=txt_col))

        card.add(
            f'<g class="rm-show" opacity="{"1" if STATIC_MODE else "0"}">'
            f'{bubble_anim}'
            f'<rect x="{bx:.1f}" y="{by}" width="{m["w"]:.1f}" height="{m["h"]}" rx="16" '
            f'fill="{bg_col}" stroke="{stroke_col}" stroke-width="1.2"/>'
            + "".join(lines_xml)
            + "</g>"
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 03: Tech Stack - 36 Tools on 3 Tilted 3D Rings (1280 x 470)
# ---------------------------------------------------------------------------

def render_tech_stack(config: dict[str, Any], icons: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 470, fonts)

    card.add_def(f"""
    <radialGradient id="cream-ball" cx="35%" cy="28%" r="70%" fx="32%" fy="26%">
      <stop offset="0%" stop-color="#FFFFFF"/>
      <stop offset="45%" stop-color="#F3EEE6"/>
      <stop offset="82%" stop-color="#D7CEC0"/>
      <stop offset="100%" stop-color="#B7AD9E"/>
    </radialGradient>
    <radialGradient id="ball-shadow" cx="50%" cy="50%" r="50%">
      <stop offset="0%" stop-color="#000000" stop-opacity="0.55"/>
      <stop offset="100%" stop-color="#000000" stop-opacity="0"/>
    </radialGradient>
    <radialGradient id="core-disc" cx="50%" cy="45%" r="55%">
      <stop offset="0%" stop-color="#22252C"/>
      <stop offset="100%" stop-color="#0F1012"/>
    </radialGradient>
    """)

    card.add(
        card.text(42, 46, "Tech Stack", font_key="bricolage-700", size=24, fill=TEXT)
        + card.text(182, 45, "· 36 tools across 3 tilted 3D orbits", font_key="fragment-400", size=14, fill=MUTED)
    )

    rings = config.get("tech_rings", [])[:3]
    centers = [(232, 272, -13.0, 1.0, 18.0), (640, 272, 11.0, -1.0, 21.0), (1048, 272, -13.0, 1.0, 19.0)]
    rx, ry = 166.0, 66.0

    for r_idx, ring in enumerate(rings):
        cx, cy, tilt_deg, direction, dur = centers[r_idx]
        tilt = math.radians(tilt_deg)
        cos_t, sin_t = math.cos(tilt), math.sin(tilt)
        ring_col = ring.get("color", TANGERINE)
        ring_title = ring.get("title", f"RING {r_idx + 1}")
        items = ring.get("items", [])[:12]

        # Small coloured mono ring title above ring
        card.add(card.text(cx, 108, ring_title, font_key="fragment-400", size=13, fill=ring_col, anchor="middle"))

        def pt(theta: float) -> tuple[float, float]:
            lx = rx * math.cos(theta)
            ly = ry * math.sin(theta)
            wx = cx + lx * cos_t - ly * sin_t
            wy = cy + lx * sin_t + ly * cos_t
            return wx, wy

        # Track path in two halves (back & front)
        back_pts = [pt(math.pi + (math.pi * k / 24)) for k in range(25)]
        front_pts = [pt(math.pi * k / 24) for k in range(25)]
        back_d = "M " + " L ".join(f"{x:.1f},{y:.1f}" for x, y in back_pts)
        front_d = "M " + " L ".join(f"{x:.1f},{y:.1f}" for x, y in front_pts)

        back_balls: list[str] = []
        front_balls: list[str] = []

        n_samples = 48
        for idx, slug in enumerate(items):
            base_theta = 2 * math.pi * idx / max(len(items), 1)
            info = icons.get(slug, {"title": slug, "hex": "333333", "path": ""})
            brand_col = ensure_contrast_on_cream(info["hex"])

            ball_graphic = (
                f'<ellipse cx="0" cy="24" rx="16" ry="5" fill="url(#ball-shadow)"/>'
                f'<circle cx="0" cy="0" r="22" fill="url(#cream-ball)" stroke="#8E8578" stroke-width="0.9"/>'
                f'<ellipse cx="-7" cy="-9" rx="7.5" ry="4" transform="rotate(-28 -7 -9)" fill="#FFFFFF" opacity="0.72"/>'
                f'{render_icon(icons, slug, -11, -11, 22, brand_col)}'
            )

            if STATIC_MODE:
                px, py = pt(base_theta)
                depth = math.sin(base_theta)  # -1 back .. +1 front
                sc = 0.68 + 0.34 * ((depth + 1.0) / 2.0)
                op = 0.56 + 0.44 * ((depth + 1.0) / 2.0)
                node = f'<g transform="translate({px:.1f},{py:.1f}) scale({sc:.3f})" opacity="{op:.2f}">{ball_graphic}</g>'
                if depth < 0:
                    back_balls.append(node)
                else:
                    front_balls.append(node)
            else:
                trans_vals: list[str] = []
                scale_vals: list[str] = []
                back_ops: list[str] = []
                front_ops: list[str] = []
                for k in range(n_samples + 1):
                    th = base_theta + direction * (2 * math.pi * k / n_samples)
                    px, py = pt(th)
                    depth = math.sin(th)
                    sc = 0.68 + 0.34 * ((depth + 1.0) / 2.0)
                    op_vis = 0.52 + 0.48 * ((depth + 1.0) / 2.0)
                    trans_vals.append(f"{px:.1f} {py:.1f}")
                    scale_vals.append(f"{sc:.3f}")
                    if depth < 0:
                        back_ops.append(f"{op_vis:.2f}")
                        front_ops.append("0")
                    else:
                        back_ops.append("0")
                        front_ops.append(f"{op_vis:.2f}")

                t_str = ";".join(trans_vals)
                s_str = ";".join(scale_vals)
                # Back ball copy
                back_balls.append(
                    f'<g>'
                    f'<animateTransform attributeName="transform" type="translate" dur="{dur}s" repeatCount="indefinite" values="{t_str}"/>'
                    f'<animate attributeName="opacity" dur="{dur}s" repeatCount="indefinite" calcMode="discrete" values="{";".join(back_ops)}"/>'
                    f'<g><animateTransform attributeName="transform" type="scale" dur="{dur}s" repeatCount="indefinite" values="{s_str}"/>'
                    f'{ball_graphic}</g></g>'
                )
                # Front ball copy
                front_balls.append(
                    f'<g>'
                    f'<animateTransform attributeName="transform" type="translate" dur="{dur}s" repeatCount="indefinite" values="{t_str}"/>'
                    f'<animate attributeName="opacity" dur="{dur}s" repeatCount="indefinite" calcMode="discrete" values="{";".join(front_ops)}"/>'
                    f'<g><animateTransform attributeName="transform" type="scale" dur="{dur}s" repeatCount="indefinite" values="{s_str}"/>'
                    f'{ball_graphic}</g></g>'
                )

        # Layer 1: Back track + back balls
        card.add(f'<path d="{back_d}" fill="none" stroke="{ring_col}" stroke-opacity="0.22" stroke-width="1.5" stroke-dasharray="4 6"/>')
        card.add(f'<g>{"".join(back_balls)}</g>')
        # Layer 2: Central 3D occluding core hub + front track
        card.add(
            f'<circle cx="{cx}" cy="{cy}" r="50" fill="url(#core-disc)" stroke="{ring_col}" stroke-opacity="0.45" stroke-width="1.5"/>'
            f'<circle cx="{cx}" cy="{cy}" r="42" fill="none" stroke="{BORDER}" stroke-width="1"/>'
            + card.text(cx, cy + 5, f"{len(items):02d}", font_key="bricolage-800", size=24, fill=ring_col, anchor="middle")
            + card.text(cx, cy + 21, "TOOLS", font_key="fragment-400", size=10, fill=MUTED, anchor="middle")
            + f'<path d="{front_d}" fill="none" stroke="{ring_col}" stroke-opacity="0.45" stroke-width="1.8"/>'
        )
        # Layer 3: Front balls
        card.add(f'<g>{"".join(front_balls)}</g>')

    # Subtle bottom legend of all 36 names? Or keep clean 3D rings without clutter. Keep rings clean + bottom caption
    card.add(
        card.text(640, 434, "3D perspective orbits · glossy cream spheres with contrast-balanced brand marks", font_key="fragment-400", size=12, fill=MUTED, anchor="middle")
    )
    return card.render()


# ---------------------------------------------------------------------------
# Card 04a: GitHub Stats Isometric 3D Bars + Gold Flipping Rank Coin (630 x 340)
# ---------------------------------------------------------------------------

def compute_rank(data: dict[str, Any]) -> str:
    score = (
        min(data["commits"], 2500) / 2500 * 35
        + min(data["stars"], 500) / 500 * 25
        + min(data["prs"], 200) / 200 * 20
        + min(data["followers"], 200) / 200 * 10
        + min(data["repos"], 50) / 50 * 10
    )
    if score >= 82:
        return "S"
    if score >= 68:
        return "A+"
    if score >= 52:
        return "A"
    if score >= 38:
        return "A-"
    if score >= 24:
        return "B+"
    return "B"


def render_stats_half(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(630, 340, fonts)

    card.add_def(f"""
    <linearGradient id="coin-gold" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="#FFF0B3"/>
      <stop offset="35%" stop-color="{BUTTER}"/>
      <stop offset="72%" stop-color="#D99B26"/>
      <stop offset="100%" stop-color="#8C5B0A"/>
    </linearGradient>
    <linearGradient id="coin-face" x1="15%" y1="10%" x2="85%" y2="90%">
      <stop offset="0%" stop-color="#FFE484"/>
      <stop offset="55%" stop-color="#E5A93B"/>
      <stop offset="100%" stop-color="#A87014"/>
    </linearGradient>
    """)

    if not STATIC_MODE:
        card.add_style("""
        @keyframes coin-flip {
          0%, 72%, 100% { transform: scaleX(1); }
          80% { transform: scaleX(0.06); }
          88% { transform: scaleX(-1); }
          94% { transform: scaleX(0.06); }
        }
        .rank-coin {
          transform-origin: 530px 176px;
          animation: coin-flip 6s ease-in-out infinite;
        }
        """)

    card.add(
        card.text(28, 42, "GitHub Stats", font_key="bricolage-700", size=22, fill=TEXT)
        + card.text(28, 62, "Log-scaled isometric activity", font_key="fragment-400", size=12, fill=MUTED)
    )

    metrics = [
        ("Commits", data["commits"], TANGERINE),
        ("Stars", data["stars"], BUTTER),
        ("PRs", data["prs"], SAGE),
        ("Issues", data["issues"], BLUSH),
        ("Repos", data["repos"], "#E07A5F"),
        ("Contrib", data["contributed_to"], "#C9B99F"),
    ]

    # Isometric floor grid
    floor_y = 278
    card.add(
        f'<polygon points="24,{floor_y} 428,{floor_y} 452,{floor_y - 26} 48,{floor_y - 26}" '
        f'fill="{SURFACE}" stroke="{BORDER}" stroke-width="1"/>'
    )
    for k in range(1, 4):
        gy = floor_y - k * 46
        card.add(f'<line x1="36" y1="{gy}" x2="438" y2="{gy}" stroke="{BORDER}" stroke-dasharray="3 5" stroke-width="1"/>')

    max_log = math.log10(max(m[1] for m in metrics) + 10)
    bar_w = 34.0
    dx_iso = 14.0
    dy_iso = -10.0

    for i, (label, val, col) in enumerate(metrics):
        bx = 44 + i * 64
        by = floor_y - 6
        ratio = math.log10(max(val, 1) + 1) / max(max_log, 1.0)
        h = 22.0 + ratio * 138.0

        top_col = col
        left_col = darken_hex(col, 0.78)
        right_col = darken_hex(col, 0.52)

        def bar_polys(ch: float) -> tuple[str, str, str]:
            # Front/left face, right iso face, top diamond
            p_left = f"{bx},{by} {bx+bar_w},{by} {bx+bar_w},{by-ch:.1f} {bx},{by-ch:.1f}"
            p_right = f"{bx+bar_w},{by} {bx+bar_w+dx_iso},{by+dy_iso} {bx+bar_w+dx_iso},{by+dy_iso-ch:.1f} {bx+bar_w},{by-ch:.1f}"
            p_top = f"{bx},{by-ch:.1f} {bx+bar_w},{by-ch:.1f} {bx+bar_w+dx_iso},{by+dy_iso-ch:.1f} {bx+dx_iso},{by+dy_iso-ch:.1f}"
            return p_left, p_right, p_top

        pl_end, pr_end, pt_end = bar_polys(h)
        pl_0, pr_0, pt_0 = bar_polys(4.0)

        if STATIC_MODE:
            card.add(
                f'<polygon points="{pl_end}" fill="{left_col}"/>'
                f'<polygon points="{pr_end}" fill="{right_col}"/>'
                f'<polygon points="{pt_end}" fill="{top_col}"/>'
                + card.text(bx + bar_w / 2 + 5, by - h - 16, f"{val:,}", font_key="fragment-400", size=12, fill=TEXT, anchor="middle")
            )
        else:
            delay = i * 0.15
            dur = 7.0
            t1 = f"{0.06 + delay/dur:.3f}"
            t2 = f"{0.20 + delay/dur:.3f}"
            kt = f"0;{t1};{t2};0.92;1"
            card.add(
                f'<polygon points="{pl_end}" fill="{left_col}">'
                f'<animate attributeName="points" dur="{dur}s" repeatCount="indefinite" keyTimes="{kt}" values="{pl_0};{pl_0};{pl_end};{pl_end};{pl_0}"/></polygon>'
                f'<polygon points="{pr_end}" fill="{right_col}">'
                f'<animate attributeName="points" dur="{dur}s" repeatCount="indefinite" keyTimes="{kt}" values="{pr_0};{pr_0};{pr_end};{pr_end};{pr_0}"/></polygon>'
                f'<polygon points="{pt_end}" fill="{top_col}">'
                f'<animate attributeName="points" dur="{dur}s" repeatCount="indefinite" keyTimes="{kt}" values="{pt_0};{pt_0};{pt_end};{pt_end};{pt_0}"/></polygon>'
                + f'<g class="rm-show"><animate attributeName="opacity" dur="{dur}s" repeatCount="indefinite" keyTimes="{kt}" values="0;0;1;1;0"/>'
                + card.text(bx + bar_w / 2 + 5, by - h - 16, f"{val:,}", font_key="fragment-400", size=12, fill=TEXT, anchor="middle")
                + "</g>"
            )

        card.add(card.text(bx + bar_w / 2 + 2, floor_y + 22, label, font_key="fragment-400", size=11.5, fill=MUTED, anchor="middle"))

    # Gold 3D Rank Coin on right
    rank = compute_rank(data)
    ccx, ccy = 530, 176
    card.add(
        f'<ellipse cx="{ccx}" cy="{ccy + 72}" rx="42" ry="9" fill="#000000" opacity="0.45"/>'
        f'<g class="rank-coin">'
        f'<circle cx="{ccx + 4}" cy="{ccy + 3}" r="58" fill="#6E4706"/>'
        f'<circle cx="{ccx}" cy="{ccy}" r="58" fill="url(#coin-gold)"/>'
        f'<circle cx="{ccx}" cy="{ccy}" r="49" fill="url(#coin-face)" stroke="#FFF2BD" stroke-opacity="0.45" stroke-width="1.5"/>'
        f'<circle cx="{ccx}" cy="{ccy}" r="43" fill="none" stroke="#8C5B0A" stroke-opacity="0.45" stroke-dasharray="3 4" stroke-width="1.2"/>'
        + card.text(ccx, ccy + 18, rank, font_key="bricolage-800", size=44, fill="#1E1505", anchor="middle")
        + card.text(ccx, ccy - 30, "RANK", font_key="fragment-400", size=9.5, fill="#4E3408", anchor="middle")
        + "</g>"
        + card.text(ccx, 274, "Overall Grade", font_key="fragment-400", size=11.5, fill=MUTED, anchor="middle")
    )

    return card.render()


# ---------------------------------------------------------------------------
# Card 04b: Most Used Languages Tilted 3D Donut (630 x 340)
# ---------------------------------------------------------------------------

def donut_slice_paths(
    cx: float, cy: float, rx: float, ry: float, irx: float, iry: float, a1: float, a2: float, depth: float
) -> tuple[str, str]:
    """Return (extruded_wall_path, top_sector_path) for a tilted 3D donut slice."""
    x1, y1 = cx + rx * math.cos(a1), cy + ry * math.sin(a1)
    x2, y2 = cx + rx * math.cos(a2), cy + ry * math.sin(a2)
    ix1, iy1 = cx + irx * math.cos(a1), cy + iry * math.sin(a1)
    ix2, iy2 = cx + irx * math.cos(a2), cy + iry * math.sin(a2)
    large = 1 if (a2 - a1) > math.pi else 0
    top_d = (
        f"M {x1:.2f},{y1:.2f} A {rx},{ry} 0 {large} 1 {x2:.2f},{y2:.2f} "
        f"L {ix2:.2f},{iy2:.2f} A {irx},{iry} 0 {large} 0 {ix1:.2f},{iy1:.2f} Z"
    )
    # Clip extruded outer wall to front half (angles in [0, pi])
    f1 = max(a1, 0.0)
    f2 = min(a2, math.pi)
    wall_d = ""
    if f2 > f1 + 0.01:
        wx1, wy1 = cx + rx * math.cos(f1), cy + ry * math.sin(f1)
        wx2, wy2 = cx + rx * math.cos(f2), cy + ry * math.sin(f2)
        wlarge = 1 if (f2 - f1) > math.pi else 0
        wall_d = (
            f"M {wx1:.2f},{wy1:.2f} A {rx},{ry} 0 {wlarge} 1 {wx2:.2f},{wy2:.2f} "
            f"L {wx2:.2f},{wy2 + depth:.2f} A {rx},{ry} 0 {wlarge} 0 {wx1:.2f},{wy1 + depth:.2f} Z"
        )
    return wall_d, top_d


def render_languages_half(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(630, 340, fonts)
    langs = data["languages"][:6]

    if not STATIC_MODE:
        card.add_style("""
        @keyframes slice-drop {
          0% { opacity: 0; transform: translateY(-28px); }
          14%, 92% { opacity: 1; transform: translateY(0px); }
          100% { opacity: 0; transform: translateY(-28px); }
        }
        @keyframes top-lift {
          0% { opacity: 0; transform: translateY(-28px); }
          14%, 32% { opacity: 1; transform: translateY(0px); }
          44%, 64% { opacity: 1; transform: translateY(-11px); }
          74%, 92% { opacity: 1; transform: translateY(0px); }
          100% { opacity: 0; transform: translateY(-28px); }
        }
        .donut-slice { animation: slice-drop 9s cubic-bezier(.2,.8,.3,1) infinite; animation-delay: var(--d); }
        .donut-top { animation: top-lift 9s ease-in-out infinite; }
        """)

    card.add(
        card.text(28, 42, "Most Used Languages", font_key="bricolage-700", size=22, fill=TEXT)
        + card.text(28, 62, "By repository bytes", font_key="fragment-400", size=12, fill=MUTED)
    )

    cx, cy = 185.0, 188.0
    rx, ry = 128.0, 68.0
    irx, iry = 62.0, 33.0
    depth = 24.0

    # Shadow under donut
    card.add(f'<ellipse cx="{cx}" cy="{cy + depth + 16}" rx="124" ry="44" fill="#000000" opacity="0.45"/>')

    # Compute angles starting at -pi/2 (or 0.15 rad so top slice spans front/right nicely)
    total_pct = sum(l["pct"] for l in langs) or 100.0
    # Start from front-left (0.25 rad) so top language sits prominently at front!
    cur_a = 0.25
    slice_elems: list[tuple[float, str]] = []
    for idx, lang in enumerate(langs):
        span = 2 * math.pi * (lang["pct"] / total_pct)
        a1 = cur_a
        a2 = cur_a + span
        cur_a = a2

        # Split across 2*pi boundary if needed for front-wall check
        segs = []
        a1_n = a1 % (2 * math.pi)
        a2_n = a1_n + span
        if a2_n > 2 * math.pi:
            segs.append((a1_n, 2 * math.pi))
            segs.append((0.0, a2_n - 2 * math.pi))
        else:
            segs.append((a1_n, a2_n))

        walls: list[str] = []
        tops: list[str] = []
        wall_col = darken_hex(lang["color"], 0.58)
        for s1, s2 in segs:
            wd, td = donut_slice_paths(cx, cy, rx, ry, irx, iry, s1, s2, depth)
            if wd:
                walls.append(f'<path d="{wd}" fill="{wall_col}"/>')
            tops.append(f'<path d="{td}" fill="{lang["color"]}" stroke="{BG}" stroke-width="1.2"/>')

        mid_a = (a1 + a2) / 2
        sort_key = math.sin(mid_a)  # draw back slices before front slices
        cls = "donut-top rm-show" if idx == 0 else "donut-slice rm-show"
        style_attr = f'style="--d:{idx * 0.12:.2f}s"' if (not STATIC_MODE and idx > 0) else ""
        g_xml = f'<g class="{cls}" {style_attr}>{"".join(walls)}{"".join(tops)}</g>'
        slice_elems.append((sort_key, g_xml))

    for _, g_xml in sorted(slice_elems, key=lambda x: x[0]):
        card.add(g_xml)

    # Center label in donut hole
    top_l = langs[0]
    card.add(
        card.text(cx, cy + 4, f"{top_l['pct']:.0f}%", font_key="bricolage-800", size=22, fill=TEXT, anchor="middle")
        + card.text(cx, cy + 20, top_l["name"], font_key="fragment-400", size=11, fill=top_l["color"], anchor="middle")
    )

    # Legend on right
    lx = 352
    ly0 = 104
    for idx, lang in enumerate(langs):
        ly = ly0 + idx * 36
        pct_str = f"{lang['pct']:.1f}%"
        card.add(
            f'<rect x="{lx}" y="{ly - 11}" width="12" height="12" rx="3.5" fill="{lang["color"]}"/>'
            + card.text(lx + 22, ly, fonts.truncate_text("bricolage-500", lang["name"], 15, 145), font_key="bricolage-500", size=15, fill=TEXT)
            + card.text(598, ly, pct_str, font_key="fragment-400", size=14, fill=MUTED, anchor="end")
            + f'<rect x="{lx + 22}" y="{ly + 8}" width="224" height="4" rx="2" fill="{SURFACE_2}"/>'
            + f'<rect x="{lx + 22}" y="{ly + 8}" width="{max(6.0, 224.0 * lang["pct"] / 100.0):.1f}" height="4" rx="2" fill="{lang["color"]}"/>'
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 05: Streak Card (1280 x 230)
# ---------------------------------------------------------------------------

def render_streak(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 230, fonts)
    st = data["streaks"]

    card.add_def(f"""
    <linearGradient id="streak-ring" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="{TANGERINE}"/>
      <stop offset="100%" stop-color="{BUTTER}"/>
    </linearGradient>
    """)

    if not STATIC_MODE:
        card.add_style("""
        @keyframes flame-flicker {
          0%, 100% { transform: scaleY(1) scaleX(1) rotate(-2deg); }
          33% { transform: scaleY(1.1) scaleX(0.94) rotate(2deg); }
          66% { transform: scaleY(0.95) scaleX(1.04) rotate(-1deg); }
        }
        .flame-anim { transform-origin: 640px 50px; animation: flame-flicker 1.3s ease-in-out infinite; }
        @keyframes ring-draw {
          0% { stroke-dashoffset: 389; }
          25%, 90% { stroke-dashoffset: var(--target-off); }
          100% { stroke-dashoffset: 389; }
        }
        .streak-arc { animation: ring-draw 8s ease-in-out infinite; }
        """)

    # Dividers
    card.add(
        f'<line x1="426" y1="32" x2="426" y2="198" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<line x1="854" y1="32" x2="854" y2="198" stroke="{BORDER}" stroke-width="1.2"/>'
    )

    # Left: Total Contributions
    card.add(
        card.text(213, 108, f"{st['total']:,}", font_key="bricolage-800", size=50, fill=TEXT, anchor="middle")
        + card.text(213, 144, "Total Contributions", font_key="bricolage-700", size=17, fill=SAGE, anchor="middle")
        + card.text(213, 174, st["total_range"], font_key="fragment-400", size=13, fill=MUTED, anchor="middle")
    )

    # Center: Current Streak with animated flame & progress ring
    ring_r = 62
    circ = 2 * math.pi * ring_r
    ratio = min(1.0, max(0.08, st["current"] / max(st["longest"], 30, 1)))
    target_off = circ * (1.0 - ratio)

    card.add(
        f'<circle cx="640" cy="108" r="{ring_r}" fill="none" stroke="{SURFACE_2}" stroke-width="7"/>'
        f'<circle cx="640" cy="108" r="{ring_r}" fill="none" stroke="url(#streak-ring)" stroke-width="7" '
        f'stroke-linecap="round" stroke-dasharray="{circ:.1f}" stroke-dashoffset="{target_off:.1f}" '
        f'transform="rotate(-90 640 108)" class="streak-arc rm-show" style="--target-off:{target_off:.1f}"/>'
        # Flame badge at top of ring
        f'<circle cx="640" cy="46" r="16" fill="{BG}"/>'
        f'<g class="flame-anim">'
        f'<path d="M640 28 C646 35 650 40 650 46 C650 51.5 645.5 56 640 56 C634.5 56 630 51.5 630 46 C630 41 633 37 635 35 C635.5 38.5 637.5 40 638.5 38 C639 34 640 30 640 28 Z" fill="{TANGERINE}"/>'
        f'<path d="M640 38 C643 41.5 645 44 645 47 C645 50 642.8 52.5 640 52.5 C637.2 52.5 635 50 635 47 C635 44 637 41.5 640 38 Z" fill="{BUTTER}"/>'
        f'</g>'
        + card.text(640, 122, f"{st['current']}", font_key="bricolage-800", size=44, fill=TANGERINE, anchor="middle")
        + card.text(640, 192, "Current Streak", font_key="bricolage-700", size=16, fill=TEXT, anchor="middle")
        + card.text(640, 213, st["current_range"], font_key="fragment-400", size=12.5, fill=MUTED, anchor="middle")
    )

    # Right: Longest Streak
    card.add(
        card.text(1067, 108, f"{st['longest']:,}", font_key="bricolage-800", size=50, fill=BUTTER, anchor="middle")
        + card.text(1067, 144, "Longest Streak", font_key="bricolage-700", size=17, fill=TEXT, anchor="middle")
        + card.text(1067, 174, st["longest_range"], font_key="fragment-400", size=13, fill=MUTED, anchor="middle")
    )

    return card.render()


# ---------------------------------------------------------------------------
# Card 06: Contribution Tetris (1280 x 350)
# ---------------------------------------------------------------------------

def render_tetris(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 355, fonts)
    weeks = data["weeks"]
    busiest = data["busiest"]
    days = data["days"]
    today_date = days[-1]["date"] if days else ""

    cell = 17
    gap = 4
    step = cell + gap  # 21
    x0 = 112
    y0 = 148

    card.add_def(f"""
    <linearGradient id="tetris-sweep" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="50%" stop-color="{BUTTER}" stop-opacity="0.72"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    """)

    if not STATIC_MODE:
        card.add_style(f"""
        @keyframes tetris-col {{
          0% {{ opacity: 0; transform: translateY(-48px); }}
          4% {{ opacity: 1; transform: translateY(3px); }}
          7% {{ opacity: 1; transform: translateY(0px); }}
          78% {{ opacity: 1; transform: translateY(0px) scale(1); }}
          86% {{ opacity: 1; transform: translateY(0px) scale(1.10); }}
          92%, 100% {{ opacity: 0; transform: translateY(0px) scale(0.15); }}
        }}
        .t-col {{
          transform-box: fill-box;
          transform-origin: center;
          animation: tetris-col 16s cubic-bezier(.2,.85,.35,1) infinite;
          animation-delay: var(--d);
        }}
        @keyframes crane-move {{
          0% {{ transform: translateX(0px); opacity: 1; }}
          56% {{ transform: translateX({52 * step}px); opacity: 1; }}
          64%, 92% {{ transform: translateX({52 * step}px); opacity: 0.25; }}
          100% {{ transform: translateX(0px); opacity: 1; }}
        }}
        .crane-trolley {{ animation: crane-move 16s linear infinite; }}
        @keyframes crane-drop {{
          0%, 100% {{ transform: translateY(0px); }}
          50% {{ transform: translateY(14px); }}
        }}
        .crane-claw {{ animation: crane-drop 0.3s ease-in-out infinite; }}
        @keyframes grid-sweep {{
          0%, 58% {{ transform: translateX(-280px); opacity: 0; }}
          60% {{ opacity: 1; }}
          76% {{ transform: translateX(1280px); opacity: 1; }}
          78%, 100% {{ transform: translateX(1280px); opacity: 0; }}
        }}
        .grid-sweep {{ animation: grid-sweep 16s ease-in-out infinite; }}
        @keyframes today-pulse {{
          0%, 100% {{ stroke-opacity: 1; stroke-width: 2; }}
          50% {{ stroke-opacity: 0.35; stroke-width: 3.2; }}
        }}
        .today-cell {{ animation: today-pulse 1.5s ease-in-out infinite; }}
        """)

    # Header & Less-to-More legend
    card.add(
        card.text(42, 42, "Contribution Tetris", font_key="bricolage-700", size=22, fill=TEXT)
        + card.text(268, 41, f"· {data['streaks']['total']:,} contributions this year", font_key="fragment-400", size=13, fill=MUTED)
    )
    leg_x = 1044
    card.add(card.text(leg_x - 10, 41, "Less", font_key="fragment-400", size=11.5, fill=MUTED, anchor="end"))
    for li, hcol in enumerate(HEAT):
        card.add(f'<rect x="{leg_x + li * 20}" y="29" width="14" height="14" rx="3.5" fill="{hcol}"/>')
    card.add(card.text(leg_x + len(HEAT) * 20 + 6, 41, "More", font_key="fragment-400", size=11.5, fill=MUTED))

    # Gantry Rail & Trolley Crane
    rail_y = 74
    card.add(
        f'<rect x="{x0 - 12}" y="{rail_y}" width="{53 * step + 20}" height="5" rx="2.5" fill="{BORDER}"/>'
        f'<rect x="{x0 - 12}" y="{rail_y + 1}" width="{53 * step + 20}" height="1.5" fill="{BUTTER}" opacity="0.35"/>'
    )
    if not STATIC_MODE:
        cx_c = x0 + cell / 2
        card.add(
            f'<g class="crane-trolley rm-hide">'
            f'<rect x="{cx_c - 16}" y="{rail_y - 8}" width="32" height="14" rx="4" fill="{BUTTER}" stroke="{BG}" stroke-width="1.2"/>'
            f'<circle cx="{cx_c - 9}" cy="{rail_y - 1}" r="2.5" fill="{BG}"/>'
            f'<circle cx="{cx_c + 9}" cy="{rail_y - 1}" r="2.5" fill="{BG}"/>'
            f'<g class="crane-claw">'
            f'<line x1="{cx_c}" y1="{rail_y + 6}" x2="{cx_c}" y2="{rail_y + 24}" stroke="{MUTED}" stroke-width="2"/>'
            f'<path d="M{cx_c - 9},{rail_y + 29} L{cx_c - 6},{rail_y + 24} L{cx_c + 6},{rail_y + 24} L{cx_c + 9},{rail_y + 29}" fill="none" stroke="{BUTTER}" stroke-width="2"/>'
            f'<rect x="{cx_c - 6}" y="{rail_y + 27}" width="12" height="12" rx="2.5" fill="{TANGERINE}"/>'
            f'</g></g>'
        )

    # Month labels & weekday labels
    last_month = ""
    last_month_wi = -10
    for wi, wk in enumerate(weeks):
        first_day = next((d for d in wk if d is not None), None)
        if first_day:
            m_lbl = dt.date.fromisoformat(first_day["date"]).strftime("%b")
            if m_lbl != last_month and wi < 51:
                if wi - last_month_wi >= 3:
                    card.add(card.text(x0 + wi * step, y0 - 12, m_lbl, font_key="fragment-400", size=11.5, fill=MUTED))
                    last_month_wi = wi
                last_month = m_lbl

    for row_i, lbl in [(1, "Mon"), (3, "Wed"), (5, "Fri")]:
        card.add(card.text(x0 - 14, y0 + row_i * step + 13, lbl, font_key="fragment-400", size=11.5, fill=MUTED, anchor="end"))

    # Grid background empty sockets + animated columns + mask for light sweep
    mask_rects: list[str] = []
    cols_svg: list[str] = []
    busiest_pos: tuple[float, float, int, str] | None = None

    for wi, wk in enumerate(weeks):
        col_cells: list[str] = []
        col_delay = round(wi * 0.165, 3)
        for ri in range(7):
            d = wk[ri] if ri < len(wk) else None
            cx_cell = x0 + wi * step
            cy_cell = y0 + ri * step
            card.add(f'<rect x="{cx_cell}" y="{cy_cell}" width="{cell}" height="{cell}" rx="3.5" fill="#14161A"/>')
            if d is None:
                continue
            lvl = d["level"]
            col_fill = HEAT[lvl]
            is_today = d["date"] == today_date
            extra_stroke = f' stroke="{TEXT}" stroke-width="2" class="today-cell"' if is_today else ""
            col_cells.append(
                f'<rect x="{cx_cell}" y="{cy_cell}" width="{cell}" height="{cell}" rx="3.5" fill="{col_fill}"{extra_stroke}/>'
            )
            if lvl > 0:
                mask_rects.append(f'<rect x="{cx_cell}" y="{cy_cell}" width="{cell}" height="{cell}" rx="3.5" fill="#FFFFFF"/>')
            if d["date"] == busiest.get("date"):
                busiest_pos = (cx_cell + cell / 2, cy_cell, d["count"], d["date"])

        if STATIC_MODE:
            cols_svg.append(f'<g>{"".join(col_cells)}</g>')
        else:
            cols_svg.append(f'<g class="t-col rm-show" style="--d:{col_delay}s">{"".join(col_cells)}</g>')

    card.add(f'<g>{"".join(cols_svg)}</g>')

    # Light sweep masked strictly to active grid squares
    if not STATIC_MODE and mask_rects:
        card.add_def(f'<mask id="tetris-mask">{"".join(mask_rects)}</mask>')
        card.add(
            f'<g mask="url(#tetris-mask)" class="rm-hide">'
            f'<rect x="0" y="{y0}" width="180" height="{7 * step}" fill="url(#tetris-sweep)" class="grid-sweep"/>'
            f'</g>'
        )

    # Busiest day tooltip (only when there are contributions > 0)
    if busiest_pos and busiest_pos[2] > 0:
        bx, by, bcnt, bdate = busiest_pos
        b_fmt = dt.date.fromisoformat(bdate).strftime("%b %d")
        tip_txt = f"Peak: {bcnt} on {b_fmt}"
        tw = fonts.measure_text("fragment-400", tip_txt, 11.5) + 20
        tx = max(x0, min(1240 - tw, bx - tw / 2))
        ty = y0 + 7 * step + 14
        card.add(
            f'<polygon points="{bx - 5},{ty} {bx + 5},{ty} {bx},{ty - 6}" fill="{TANGERINE}"/>'
            f'<rect x="{tx:.1f}" y="{ty}" width="{tw:.1f}" height="24" rx="8" fill="{SURFACE_2}" stroke="{TANGERINE}" stroke-width="1.2"/>'
            + card.text(tx + tw / 2, ty + 16, tip_txt, font_key="fragment-400", size=11.5, fill=TEXT, anchor="middle")
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 07: Contribution Activity Last 60 Days 3D Extruded Ribbon (1280 x 320)
# ---------------------------------------------------------------------------

def render_activity_ribbon(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 320, fonts)
    last60 = data["days"][-60:]
    if not last60:
        last60 = [{"date": "2026-12-01", "count": 1}] * 60

    raw_max_c = max(d["count"] for d in last60)
    max_c = max(raw_max_c, 1)
    peak_idx = max(range(len(last60)), key=lambda i: last60[i]["count"])
    peak_day = last60[peak_idx]

    card.add_def(f"""
    <linearGradient id="ribbon-front" x1="0%" y1="0%" x2="0%" y2="100%">
      <stop offset="0%" stop-color="{TANGERINE}" stop-opacity="0.95"/>
      <stop offset="60%" stop-color="#8C3E14" stop-opacity="0.85"/>
      <stop offset="100%" stop-color="#1E140E" stop-opacity="0.92"/>
    </linearGradient>
    <radialGradient id="dot-glow" cx="50%" cy="50%" r="50%">
      <stop offset="0%" stop-color="#FFFFFF"/>
      <stop offset="45%" stop-color="{BUTTER}"/>
      <stop offset="100%" stop-color="{TANGERINE}" stop-opacity="0"/>
    </radialGradient>
    """)

    if not STATIC_MODE:
        card.add_style("""
        @keyframes ribbon-rise {
          0% { transform: scaleY(0.05); opacity: 0.25; }
          20%, 88% { transform: scaleY(1); opacity: 1; }
          100% { transform: scaleY(0.05); opacity: 0.25; }
        }
        .ribbon-rise { transform-origin: 640px 270px; animation: ribbon-rise 10s cubic-bezier(.2,.8,.3,1) infinite; }
        """)

    # Header
    p_fmt = dt.date.fromisoformat(peak_day["date"]).strftime("%b %d")
    peak_pill = (
        f'<rect x="1062" y="24" width="178" height="26" rx="13" fill="{SURFACE}" stroke="{BUTTER}" stroke-width="1"/>'
        + card.text(1151, 41, f"Peak: {peak_day['count']} on {p_fmt}", font_key="fragment-400", size=12, fill=BUTTER, anchor="middle")
        if raw_max_c > 0 else ""
    )
    card.add(
        card.text(42, 42, "Contribution Activity", font_key="bricolage-700", size=22, fill=TEXT)
        + card.text(280, 41, "· Last 60 days · 3D extruded ribbon", font_key="fragment-400", size=13, fill=MUTED)
        + peak_pill
    )

    # Isometric projection helpers
    x_start = 82.0
    dx = 17.6
    dy_tilt = 0.22
    depth_dx = 48.0
    depth_dy = -32.0
    base_y = 268.0
    max_h = 148.0

    def proj(i: int, depth: float, h: float) -> tuple[float, float]:
        px = x_start + i * dx + depth * depth_dx
        py = base_y - i * dy_tilt + depth * depth_dy - h
        return px, py

    # Isometric floor grid
    for d_frac in (0.0, 0.33, 0.66, 1.0):
        x1, y1 = proj(0, d_frac, 0)
        x2, y2 = proj(len(last60) - 1, d_frac, 0)
        card.add(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{BORDER}" stroke-width="1"/>')
    for i in range(0, len(last60), 10):
        x1, y1 = proj(i, 0.0, 0)
        x2, y2 = proj(i, 1.0, 0)
        card.add(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{BORDER}" stroke-width="1"/>')
        d_lbl = dt.date.fromisoformat(last60[i]["date"]).strftime("%b %d")
        card.add(card.text(x1, y1 + 20, d_lbl, font_key="fragment-400", size=11, fill=MUTED, anchor="middle"))

    heights = [4.0 + (d["count"] / max_c) * max_h for d in last60]
    front_top_pts = [proj(i, 0.0, heights[i]) for i in range(len(last60))]
    front_bot_pts = [proj(i, 0.0, 0.0) for i in range(len(last60))]
    back_top_pts = [proj(i, 1.0, heights[i]) for i in range(len(last60))]

    # Front extruded polygon
    front_poly = front_top_pts + list(reversed(front_bot_pts))
    front_pts_str = " ".join(f"{x:.1f},{y:.1f}" for x, y in front_poly)

    # Roof quads shaded butter -> tangerine by height
    roof_quads: list[str] = []
    for i in range(len(last60) - 1):
        h_avg = (heights[i] + heights[i + 1]) / (2 * max_h)
        q_col = blend_hex(BUTTER, TANGERINE, min(1.0, max(0.0, h_avg)))
        f0, f1 = front_top_pts[i], front_top_pts[i + 1]
        b1, b0 = back_top_pts[i + 1], back_top_pts[i]
        pts = f"{f0[0]:.1f},{f0[1]:.1f} {f1[0]:.1f},{f1[1]:.1f} {b1[0]:.1f},{b1[1]:.1f} {b0[0]:.1f},{b0[1]:.1f}"
        roof_quads.append(f'<polygon points="{pts}" fill="{q_col}" stroke="{q_col}" stroke-width="0.6"/>')

    ridge_path = "M " + " L ".join(f"{x:.1f},{y:.1f}" for x, y in front_top_pts)
    ribbon_cls = "ribbon-rise rm-show" if not STATIC_MODE else ""
    motion_el = ""
    if not STATIC_MODE:
        motion_el = (
            f'<g class="rm-hide">'
            f'<circle r="14" fill="url(#dot-glow)"/>'
            f'<circle r="4.5" fill="#FFFFFF" stroke="{TANGERINE}" stroke-width="2"/>'
            f'<animateMotion dur="7s" repeatCount="indefinite" path="{ridge_path}"/>'
            f'</g>'
        )

    # Peak tag right on the peak vertex (only when max > 0)
    pk_x, pk_y = front_top_pts[peak_idx]
    peak_pin = ""
    if raw_max_c > 0:
        peak_pin = (
            f'<line x1="{pk_x:.1f}" y1="{pk_y:.1f}" x2="{pk_x:.1f}" y2="{pk_y - 22:.1f}" stroke="{BUTTER}" stroke-width="1.5"/>'
            f'<circle cx="{pk_x:.1f}" cy="{pk_y:.1f}" r="4.5" fill="{BUTTER}" stroke="{BG}" stroke-width="1.5"/>'
            f'<rect x="{pk_x - 32:.1f}" y="{pk_y - 42:.1f}" width="64" height="20" rx="6" fill="{SURFACE_2}" stroke="{BUTTER}" stroke-width="1"/>'
            + card.text(pk_x, pk_y - 28, f"{peak_day['count']} max", font_key="fragment-400", size=11, fill=BUTTER, anchor="middle")
        )
    card.add(
        f'<g class="{ribbon_cls}">'
        f'<polygon points="{front_pts_str}" fill="url(#ribbon-front)"/>'
        f'{"".join(roof_quads)}'
        f'<path d="{ridge_path}" fill="none" stroke="{BUTTER}" stroke-width="2"/>'
        f'{motion_el}'
        f'{peak_pin}'
        + "</g>"
    )

    return card.render()


# ---------------------------------------------------------------------------
# Card 08: Trophy Cabinet - 7 Auto-Ranked 3D Metal Trophies (1280 x 330)
# ---------------------------------------------------------------------------

def render_trophies(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 330, fonts)

    specs = [
        ("Commits", data["commits"], 300, 1000, f"{data['commits']:,}"),
        ("Stars", data["stars"], 50, 200, f"{data['stars']:,}"),
        ("PRs", data["prs"], 25, 100, f"{data['prs']:,}"),
        ("Repos", data["repos"], 12, 30, f"{data['repos']:,}"),
        ("Followers", data["followers"], 25, 100, f"{data['followers']:,}"),
        ("Issues", data["issues"], 15, 50, f"{data['issues']:,}"),
        ("Years", data["years"], 2.0, 4.0, f"{data['years']:.1f}y"),
    ]

    # Define sliding cylindrical metallic gradients for Gold, Silver, Bronze
    metal_defs = {
        "GOLD": ("#9E6B10", "#FFD45C", "#FFF6C7", "#C9891D"),
        "SILVER": ("#6D727B", "#C5CBD4", "#F4F6F9", "#8E949E"),
        "BRONZE": ("#703F21", "#CE8150", "#FFD2B3", "#985832"),
    }
    for m_name, (c1, c2, hi, c3) in metal_defs.items():
        slide_anim = (
            '<animate attributeName="x1" values="-60%;40%;-60%" dur="4.8s" repeatCount="indefinite"/>'
            '<animate attributeName="x2" values="40%;140%;40%" dur="4.8s" repeatCount="indefinite"/>'
            if not STATIC_MODE else ""
        )
        card.add_def(f"""
        <linearGradient id="metal-{m_name}" x1="0%" y1="0%" x2="100%" y2="0%">
          <stop offset="0%" stop-color="{c1}"/>
          <stop offset="30%" stop-color="{c2}"/>
          <stop offset="50%" stop-color="{hi}"/>
          <stop offset="72%" stop-color="{c2}"/>
          <stop offset="100%" stop-color="{c3}"/>
          {slide_anim}
        </linearGradient>
        <linearGradient id="spot-{m_name}" x1="0%" y1="0%" x2="0%" y2="100%">
          <stop offset="0%" stop-color="{c2}" stop-opacity="0.22"/>
          <stop offset="100%" stop-color="{c2}" stop-opacity="0"/>
        </linearGradient>
        """)

    if not STATIC_MODE:
        card.add_style("""
        @keyframes trophy-float {
          0%, 100% { transform: translateY(0px); }
          50% { transform: translateY(-6px); }
        }
        .tr-float { animation: trophy-float 3.4s ease-in-out infinite; animation-delay: var(--d); }
        """)

    card.add(
        card.text(42, 42, "Trophy Cabinet", font_key="bricolage-700", size=22, fill=TEXT)
        + card.text(224, 41, "· 7 auto-ranked milestones", font_key="fragment-400", size=13, fill=MUTED)
    )

    for idx, (cat, val, silver_t, gold_t, disp_val) in enumerate(specs):
        cx = 112 + idx * 176
        if val >= gold_t:
            tier, rank_l, acc, prog = "GOLD", "S", BUTTER, 1.0
        elif val >= silver_t:
            tier, rank_l, acc, prog = "SILVER", "A", "#D3D8DF", min(1.0, (val - silver_t) / max(gold_t - silver_t, 1e-6))
        else:
            tier, rank_l, acc, prog = "BRONZE", "B", "#DE8E5C", min(1.0, val / max(silver_t, 1e-6))

        # Spotlight cone
        card.add(f'<polygon points="{cx - 18},62 {cx + 18},62 {cx + 68},218 {cx - 68},218" fill="url(#spot-{tier})"/>')

        # 3D Pedestal
        py = 216
        card.add(
            f'<polygon points="{cx - 52},{py} {cx + 52},{py} {cx + 42},{py - 12} {cx - 42},{py - 12}" fill="#262930" stroke="{BORDER}" stroke-width="1"/>'
            f'<rect x="{cx - 52}" y="{py}" width="104" height="34" rx="4" fill="{SURFACE}" stroke="{BORDER}" stroke-width="1"/>'
            + card.text(cx, py + 16, cat.upper(), font_key="fragment-400", size=10.5, fill=MUTED, anchor="middle")
            + card.text(cx, py + 30, disp_val, font_key="bricolage-700", size=13.5, fill=TEXT, anchor="middle")
        )

        # Floating 3D Trophy Cup
        ty = 90
        float_cls = "tr-float" if not STATIC_MODE else ""
        float_style = f'style="--d:{idx * 0.32:.2f}s"' if not STATIC_MODE else ""
        card.add(
            f'<g class="{float_cls}" {float_style}>'
            # Handles
            f'<path d="M{cx - 28},{ty + 14} C{cx - 44},{ty + 14} {cx - 44},{ty + 42} {cx - 22},{ty + 44}" fill="none" stroke="url(#metal-{tier})" stroke-width="4.5" stroke-linecap="round"/>'
            f'<path d="M{cx + 28},{ty + 14} C{cx + 44},{ty + 14} {cx + 44},{ty + 42} {cx + 22},{ty + 44}" fill="none" stroke="url(#metal-{tier})" stroke-width="4.5" stroke-linecap="round"/>'
            # Cup bowl
            f'<path d="M{cx - 29},{ty + 6} H{cx + 29} L{cx + 22},{ty + 46} C{cx + 19},{ty + 62} {cx + 7},{ty + 68} {cx},{ty + 68} C{cx - 7},{ty + 68} {cx - 19},{ty + 62} {cx - 22},{ty + 46} Z" fill="url(#metal-{tier})" stroke="#0F1012" stroke-opacity="0.35" stroke-width="1"/>'
            f'<ellipse cx="{cx}" cy="{ty + 6}" rx="29" ry="5.5" fill="#1F2126" stroke="url(#metal-{tier})" stroke-width="2.5"/>'
            # Stem & Base
            f'<rect x="{cx - 5}" y="{ty + 67}" width="10" height="22" fill="url(#metal-{tier})"/>'
            f'<path d="M{cx - 20},{ty + 96} H{cx + 20} L{cx + 15},{ty + 88} H{cx - 15} Z" fill="url(#metal-{tier})"/>'
            # Engraved Rank
            + card.text(cx, ty + 45, rank_l, font_key="bricolage-800", size=24, fill="#1E1810", anchor="middle")
            + "</g>"
        )

        # Progress bar below pedestal
        bar_w = 104
        card.add(
            f'<rect x="{cx - bar_w / 2}" y="264" width="{bar_w}" height="6" rx="3" fill="{SURFACE_2}"/>'
            f'<rect x="{cx - bar_w / 2}" y="264" width="{max(6.0, bar_w * prog):.1f}" height="6" rx="3" fill="{acc}"/>'
            + card.text(cx, 288, tier, font_key="fragment-400", size=10.5, fill=acc, anchor="middle")
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 09: GitHub Achievements Hexagon Badges (1280 x 300)
# ---------------------------------------------------------------------------

def achievement_glyph(key: str, cx: float, cy: float, col: str) -> str:
    if key == "pull_shark":
        return (
            f'<path d="M{cx - 16},{cy + 12} Q{cx - 4},{cy - 18} {cx + 12},{cy - 14} '
            f'Q{cx + 6},{cy - 2} {cx + 16},{cy + 12} Q{cx},{cy + 4} {cx - 16},{cy + 12} Z" fill="{col}"/>'
            f'<circle cx="{cx + 2}" cy="{cy - 4}" r="2.2" fill="{BG}"/>'
        )
    if key == "quickdraw":
        return (
            f'<circle cx="{cx}" cy="{cy}" r="18" fill="none" stroke="{col}" stroke-width="2" stroke-dasharray="6 4"/>'
            f'<polygon points="{cx + 2},{cy - 13} {cx - 8},{cy + 2} {cx},{cy + 2} {cx - 3},{cy + 14} {cx + 9},{cy - 2} {cx + 1},{cy - 2}" fill="{BUTTER}"/>'
        )
    if key == "yolo":
        return (
            f'<path d="M{cx},{cy - 18} C{cx + 9},{cy - 8} {cx + 9},{cy + 6} {cx},{cy + 14} '
            f'C{cx - 9},{cy + 6} {cx - 9},{cy - 8} {cx},{cy - 18} Z" fill="{col}"/>'
            f'<circle cx="{cx}" cy="{cy - 4}" r="3.5" fill="{BG}"/>'
            f'<path d="M{cx - 5},{cy + 14} L{cx},{cy + 22} L{cx + 5},{cy + 14} Z" fill="{BUTTER}"/>'
        )
    if key == "pair":
        return (
            f'<circle cx="{cx - 8}" cy="{cy}" r="9" fill="none" stroke="{col}" stroke-width="3"/>'
            f'<circle cx="{cx + 8}" cy="{cy}" r="9" fill="none" stroke="{BUTTER}" stroke-width="3"/>'
            f'<circle cx="{cx}" cy="{cy}" r="3" fill="{TEXT}"/>'
        )
    if key == "starstruck":
        pts = []
        for k in range(10):
            r = 18 if k % 2 == 0 else 7.5
            a = -math.pi / 2 + k * math.pi / 5
            pts.append(f"{cx + r * math.cos(a):.1f},{cy + r * math.sin(a):.1f}")
        return f'<polygon points="{" ".join(pts)}" fill="{col}"/>'
    # galaxy_brain / arctic / default
    return (
        f'<ellipse cx="{cx}" cy="{cy}" rx="18" ry="7" transform="rotate(-30 {cx} {cy})" fill="none" stroke="{col}" stroke-width="2"/>'
        f'<ellipse cx="{cx}" cy="{cy}" rx="18" ry="7" transform="rotate(30 {cx} {cy})" fill="none" stroke="{BUTTER}" stroke-width="2"/>'
        f'<circle cx="{cx}" cy="{cy}" r="5.5" fill="{TEXT}"/>'
    )


def render_achievements(data: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 300, fonts)
    achs = data.get("achievements", [])[:6]
    accents = [TANGERINE, BUTTER, SAGE, BLUSH, TANGERINE, SAGE]

    if not STATIC_MODE:
        card.add_style("""
        @keyframes hex-spin {
          0% { opacity: 0; transform: scale(0.4) rotate(-40deg); }
          10%, 66% { opacity: 1; transform: scale(1) rotate(0deg); }
          74% { opacity: 1; transform: scaleX(0.08) scaleY(1); }
          82%, 94% { opacity: 1; transform: scale(1) rotate(0deg); }
          100% { opacity: 0.9; transform: scale(1) rotate(0deg); }
        }
        .hex-badge {
          transform-box: fill-box;
          transform-origin: center;
          animation: hex-spin 12s ease-in-out infinite;
          animation-delay: var(--d);
        }
        """)

    card.add(
        card.text(42, 42, "GitHub Achievements", font_key="bricolage-700", size=22, fill=TEXT)
        + card.text(286, 41, f"· {len(achs)} unlocked badges", font_key="fragment-400", size=13, fill=MUTED)
    )

    n = max(len(achs), 1)
    spacing = min(195.0, 1120.0 / n)
    start_x = 640.0 - ((n - 1) * spacing) / 2.0
    cy = 152.0
    r_hex = 56.0

    for idx, ach in enumerate(achs):
        cx = start_x + idx * spacing
        col = accents[idx % len(accents)]
        pts_outer = " ".join(
            f"{cx + r_hex * math.cos(math.pi / 6 + k * math.pi / 3):.1f},{cy + r_hex * math.sin(math.pi / 6 + k * math.pi / 3):.1f}"
            for k in range(6)
        )
        pts_inner = " ".join(
            f"{cx + (r_hex - 7) * math.cos(math.pi / 6 + k * math.pi / 3):.1f},{cy + (r_hex - 7) * math.sin(math.pi / 6 + k * math.pi / 3):.1f}"
            for k in range(6)
        )
        cls = "hex-badge rm-show" if not STATIC_MODE else ""
        st = f'style="--d:{idx * 0.25:.2f}s"' if not STATIC_MODE else ""

        tier_chip = ""
        if ach.get("tier", 1) > 1:
            tier_chip = (
                f'<rect x="{cx + 22}" y="{cy + 28}" width="32" height="20" rx="10" fill="{col}" stroke="{BG}" stroke-width="2"/>'
                + card.text(cx + 38, cy + 42, f"x{ach['tier']}", font_key="fragment-400", size=11, fill=BG, anchor="middle")
            )

        card.add(
            f'<g class="{cls}" {st}>'
            f'<polygon points="{pts_outer}" fill="{SURFACE_2}" stroke="{col}" stroke-width="2.2"/>'
            f'<polygon points="{pts_inner}" fill="{SURFACE}" stroke="{BORDER}" stroke-width="1"/>'
            f'{achievement_glyph(ach["key"], cx, cy, col)}'
            f'{tier_chip}'
            f'</g>'
            + card.text(cx, 246, fonts.truncate_text("bricolage-700", ach["name"], 14.5, spacing - 16), font_key="bricolage-700", size=14.5, fill=TEXT, anchor="middle")
            + card.text(cx, 266, f"Tier x{ach.get('tier', 1)}" if ach.get("tier", 1) > 1 else "Unlocked", font_key="fragment-400", size=11.5, fill=MUTED, anchor="middle")
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 10: Competitive Programming - 4 Solid-Colour Cards (1280 x 250)
# ---------------------------------------------------------------------------

def render_cp(config: dict[str, Any], icons: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(1280, 250, fonts, transparent_outer=True)
    platforms = config.get("cp_platforms", [])[:4]

    card.add_def("""
    <linearGradient id="cp-shine" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.32"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    """)

    if not STATIC_MODE:
        card.add_style("""
        @keyframes cp-float {
          0%, 100% { transform: translateY(0px); }
          50% { transform: translateY(-5px); }
        }
        .cp-card { animation: cp-float 4s ease-in-out infinite; animation-delay: var(--d); }
        @keyframes cp-shine-move {
          0%, 35% { transform: translateX(-180px) skewX(-20deg); opacity: 0; }
          45% { opacity: 1; }
          68% { transform: translateX(400px) skewX(-20deg); opacity: 1; }
          72%, 100% { transform: translateX(400px) skewX(-20deg); opacity: 0; }
        }
        .cp-shine { animation: cp-shine-move 6s ease-in-out infinite; animation-delay: var(--d); }
        """)

    cw = 305
    cgap = 20
    ch = 228
    cy = 11

    for idx, p in enumerate(platforms):
        cx = idx * (cw + cgap)
        bg = p.get("color", TANGERINE)
        clip_id = f"cp-clip-{idx}"
        card.add_def(f'<clipPath id="{clip_id}"><rect x="{cx}" y="{cy}" width="{cw}" height="{ch}" rx="18"/></clipPath>')

        cls = "cp-card" if not STATIC_MODE else ""
        st = f'style="--d:{idx * 0.45:.2f}s"' if not STATIC_MODE else ""
        shine_el = (
            f'<rect x="{cx - 40}" y="{cy - 10}" width="90" height="{ch + 20}" fill="url(#cp-shine)" class="cp-shine rm-hide" style="--d:{idx * 0.7:.2f}s"/>'
            if not STATIC_MODE else ""
        )

        prog_w = cw - 48
        prog = min(1.0, max(0.05, float(p.get("progress", 0.7))))
        card.add(
            f'<g class="{cls}" {st}>'
            f'<rect x="{cx}" y="{cy}" width="{cw}" height="{ch}" rx="18" fill="{bg}"/>'
            f'<g clip-path="url(#{clip_id})">'
            f'<g opacity="0.13">{render_icon(icons, p["icon"], cx + cw - 110, cy + ch - 110, 128, BG)}</g>'
            f'{shine_el}'
            f'</g>'
            f'{render_icon(icons, p["icon"], cx + 24, cy + 24, 24, BG)}'
            + card.text(cx + 56, cy + 42, p["name"], font_key="bricolage-700", size=19, fill=BG)
            + card.text(cx + 24, cy + 106, p["metric"], font_key="bricolage-800", size=44, fill=BG)
            + card.text(cx + 24, cy + 132, p["metric_label"], font_key="bricolage-700", size=14, fill="#241F1A")
            + card.text(cx + 24, cy + 162, fonts.truncate_text("fragment-400", p["rank_line"], 12, cw - 48), font_key="fragment-400", size=12, fill="#241F1A")
            + f'<rect x="{cx + 24}" y="{cy + 188}" width="{prog_w}" height="8" rx="4" fill="#0F1012" fill-opacity="0.18"/>'
            + f'<rect x="{cx + 24}" y="{cy + 188}" width="{prog_w * prog:.1f}" height="8" rx="4" fill="{BG}"/>'
            + "</g>"
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 11: Four Solid-Colour Project Half-Cards (630 x 240 each)
# ---------------------------------------------------------------------------

def render_project_card(proj: dict[str, Any], idx: int, icons: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(630, 240, fonts, transparent_outer=True)
    bg = proj.get("color", TANGERINE)

    card.add_def(f"""
    <clipPath id="proj-clip"><rect x="0" y="0" width="630" height="240" rx="18"/></clipPath>
    <linearGradient id="proj-shine" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.28"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    """)

    if not STATIC_MODE:
        card.add_style(f"""
        @keyframes proj-shine-move {{
          0%, 40% {{ transform: translateX(-180px) skewX(-20deg); opacity: 0; }}
          52% {{ opacity: 1; }}
          74% {{ transform: translateX(760px) skewX(-20deg); opacity: 1; }}
          78%, 100% {{ transform: translateX(760px) skewX(-20deg); opacity: 0; }}
        }}
        .p-shine {{ animation: proj-shine-move 7.5s ease-in-out infinite; animation-delay: {idx * 0.9:.2f}s; }}
        """)

    # Solid rounded card + faint repo watermark + shine
    shine = '<rect x="-60" y="0" width="120" height="240" fill="url(#proj-shine)" class="p-shine rm-hide"/>' if not STATIC_MODE else ""
    card.add(
        f'<rect x="0" y="0" width="630" height="240" rx="18" fill="{bg}"/>'
        f'<g clip-path="url(#proj-clip)">{shine}</g>'
    )

    # Top row: repo icon + name + Public chip + stars
    vis = proj.get("visibility", "Public")
    vis_w = fonts.measure_text("fragment-400", vis, 12) + 22
    card.add(
        f'<g transform="translate(28, 30)"><path d="M2 2.5A2.5 2.5 0 0 1 4.5 0h8.75a.75.75 0 0 1 .75.75v12.5a.75.75 0 0 1-.75.75h-2.5a.75.75 0 0 1 0-1.5h1.75v-2h-8a1 1 0 0 0-.714 1.7.75.75 0 1 1-1.072 1.05A2.495 2.495 0 0 1 2 11.5v-9z" fill="{BG}" transform="scale(1.45)"/></g>'
        + card.text(60, 48, fonts.truncate_text("bricolage-800", proj["name"], 26, 390), font_key="bricolage-800", size=26, fill=BG)
        + f'<rect x="{602 - vis_w:.1f}" y="27" width="{vis_w:.1f}" height="26" rx="13" fill="#0F1012" fill-opacity="0.14" stroke="{BG}" stroke-opacity="0.35" stroke-width="1.2"/>'
        + card.text(602 - vis_w / 2, 44, vis, font_key="fragment-400", size=12, fill=BG, anchor="middle")
    )

    # Two-line wrapped description
    lines = fonts.wrap_text("bricolage-500", proj["description"], 16.5, 570, max_lines=2)
    for li, ln in enumerate(lines):
        card.add(card.text(28, 96 + li * 25, ln, font_key="bricolage-500", size=16.5, fill="#1B1815"))

    # Bottom row: Language pill + tech-logo chips + stars
    lang = proj.get("language", "Code")
    lang_w = fonts.measure_text("fragment-400", lang, 13) + 36
    card.add(
        f'<rect x="28" y="180" width="{lang_w:.1f}" height="32" rx="16" fill="{BG}"/>'
        f'<circle cx="44" cy="196" r="4.5" fill="{bg}"/>'
        + card.text(55, 200.5, lang, font_key="fragment-400", size=13, fill=TEXT)
    )

    # Star badge next to language pill
    stars = proj.get("stars", 0)
    st_x = 28 + lang_w + 10
    st_txt = f"{stars}"
    st_w = fonts.measure_text("fragment-400", st_txt, 13) + 36
    card.add(
        f'<rect x="{st_x:.1f}" y="180" width="{st_w:.1f}" height="32" rx="16" fill="#0F1012" fill-opacity="0.14"/>'
        f'<polygon points="{st_x+16},188 {st_x+18.2},192.6 {st_x+23.2},193.3 {st_x+19.6},196.8 {st_x+20.4},201.8 {st_x+16},199.4 {st_x+11.6},201.8 {st_x+12.4},196.8 {st_x+8.8},193.3 {st_x+13.8},192.6" fill="{BG}"/>'
        + card.text(st_x + 28, 200.5, st_txt, font_key="fragment-400", size=13, fill=BG)
    )

    # Tech-logo chips on bottom right
    techs = proj.get("tech", [])[:4]
    for ti, slug in enumerate(reversed(techs)):
        tx = 602 - 34 - ti * 40
        card.add(
            f'<rect x="{tx}" y="180" width="34" height="32" rx="10" fill="{BG}"/>'
            f'{render_icon(icons, slug, tx + 8, 187, 18, bg)}'
        )

    return card.render()


# ---------------------------------------------------------------------------
# Card 12: 7 Link Buttons (172 x 74 each) + Monospace Footer (1280 x 72)
# ---------------------------------------------------------------------------

def render_link_button(link: dict[str, Any], idx: int, icons: dict[str, Any], fonts: FontManager) -> str:
    card = SvgCard(172, 74, fonts)
    acc = link.get("accent", TANGERINE)

    if not STATIC_MODE:
        card.add_style(f"""
        @keyframes glow-bar {{
          0%, 100% {{ opacity: 0.45; transform: scaleX(0.55); }}
          50% {{ opacity: 1; transform: scaleX(1); }}
        }}
        .btn-glow {{ transform-origin: 86px 66px; animation: glow-bar 3.2s ease-in-out infinite; animation-delay: {idx * 0.28:.2f}s; }}
        """)

    lbl = link.get("label", "Link")
    fs = 15.0 if len(lbl) > 8 else 16.0
    card.add(
        f'<rect x="12" y="12" width="148" height="46" rx="10" fill="{SURFACE}"/>'
        f'{render_icon(icons, link["icon"], 22, 25, 20, acc)}'
        + card.text(49, 40, lbl, font_key="bricolage-700", size=fs, fill=TEXT)
        + f'<rect x="24" y="64" width="124" height="4" rx="2" fill="{acc}" class="btn-glow"/>'
    )
    return card.render()


def render_footer(fonts: FontManager) -> str:
    card = SvgCard(1280, 72, fonts)
    msg = "Thanks for stopping by — let's build something that scales."
    fs = 16.0
    mw = fonts.measure_text("fragment-400", msg, fs)
    x0 = (1280 - mw) / 2.0

    if not STATIC_MODE:
        card.add_style("""
        @keyframes f-cursor { 0%, 49% { opacity: 1; } 50%, 100% { opacity: 0; } }
        .f-cur { animation: f-cursor 0.9s steps(1) infinite; }
        """)

    if STATIC_MODE:
        card.add(
            card.text(x0, 42, msg, font_key="fragment-400", size=fs, fill=TEXT)
            + f'<rect x="{x0 + mw + 4:.1f}" y="27" width="10" height="19" rx="2" fill="{TANGERINE}"/>'
        )
    else:
        nchars = len(msg)
        char_w = mw / nchars
        steps_w: list[str] = []
        steps_cx: list[str] = []
        # 12s cycle: 0..4s type in, 4..9.5s hold, 9.5..11.2s erase, 11.2..12s pause
        for f in range(120):
            sec = f * 0.1
            if sec < 4.0:
                ch = int((sec / 4.0) * nchars)
            elif sec < 9.5:
                ch = nchars
            elif sec < 11.2:
                ch = int((1.0 - (sec - 9.5) / 1.7) * nchars)
            else:
                ch = 0
            w_val = ch * char_w
            steps_w.append(f"{w_val:.1f}")
            steps_cx.append(f"{x0 + w_val + 4:.1f}")

        card.add_def(
            f'<clipPath id="footer-clip"><rect x="{x0:.1f}" y="18" width="{mw:.1f}" height="36">'
            f'<animate attributeName="width" dur="12s" repeatCount="indefinite" calcMode="discrete" values="{";".join(steps_w)}"/>'
            f'</rect></clipPath>'
        )
        card.add(
            f'<g clip-path="url(#footer-clip)" class="rm-show rm-unclip">'
            + card.text(x0, 42, msg, font_key="fragment-400", size=fs, fill=TEXT)
            + "</g>"
            + f'<rect x="{x0 + 4:.1f}" y="27" width="10" height="19" rx="2" fill="{TANGERINE}" class="f-cur rm-hide">'
            + f'<animate attributeName="x" dur="12s" repeatCount="indefinite" calcMode="discrete" values="{";".join(steps_cx)}"/>'
            + "</rect>"
        )

    return card.render()


# ---------------------------------------------------------------------------
# Main orchestrator
# ---------------------------------------------------------------------------

def write_svg(filename: str, content: str) -> Path:
    CARDS_DIR.mkdir(parents=True, exist_ok=True)
    out = CARDS_DIR / filename
    out.write_text(content, encoding="utf-8")
    return out


def main() -> int:
    config = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    icons = json.loads(ICONS_PATH.read_text(encoding="utf-8"))
    fonts = FontManager()

    data = fetch_github_data(config)
    avatar_b64, tiles = load_avatar_and_tiles(data["username"], data.get("avatar_url"))

    written: list[Path] = []
    written.append(write_svg("01-header.svg", render_header(config, data, icons, fonts, avatar_b64, tiles)))
    written.append(write_svg("02-about.svg", render_about_chat(config, fonts, avatar_b64)))
    written.append(write_svg("03-tech-stack.svg", render_tech_stack(config, icons, fonts)))
    written.append(write_svg("04a-stats.svg", render_stats_half(data, fonts)))
    written.append(write_svg("04b-languages.svg", render_languages_half(data, fonts)))
    written.append(write_svg("05-streak.svg", render_streak(data, fonts)))
    written.append(write_svg("06-tetris.svg", render_tetris(data, fonts)))
    written.append(write_svg("07-activity.svg", render_activity_ribbon(data, fonts)))
    written.append(write_svg("08-trophies.svg", render_trophies(data, fonts)))
    written.append(write_svg("09-achievements.svg", render_achievements(data, fonts)))
    written.append(write_svg("10-cp.svg", render_cp(config, icons, fonts)))

    for idx, proj in enumerate(config.get("projects", [])[:4]):
        written.append(write_svg(f"11{chr(97 + idx)}-project-{idx + 1}.svg", render_project_card(proj, idx, icons, fonts)))

    for idx, link in enumerate(config.get("links", [])[:7]):
        written.append(write_svg(f"12{chr(97 + idx)}-btn-{link['id']}.svg", render_link_button(link, idx, icons, fonts)))

    written.append(write_svg("12-footer.svg", render_footer(fonts)))

    mode_lbl = "STATIC=1" if STATIC_MODE else "animated"
    print(f"[render] Generated {len(written)} SVG cards ({mode_lbl}) in {CARDS_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
