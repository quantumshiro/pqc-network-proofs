#!/usr/bin/env python3
"""Verify the linked editions locally, including offline HTML anchors and assets."""
import argparse
import hashlib
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit


class Markup(HTMLParser):
    def __init__(self):
        super().__init__()
        self.keys = set()
        self.links = []
        self.totals = dict(img=0, table=0, math=0)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        key = attrs.get("id") or (attrs.get("name") if tag == "a" else None)
        if key and key in self.keys:
            raise ValueError(f"Duplicate anchor {key}")
        if key:
            self.keys.add(key)
        if tag in self.totals:
            self.totals[tag] += 1
        if tag == "img" and not attrs.get("alt"):
            raise ValueError("Missing alt text")
        if tag == "script" and attrs.get("src"):
            raise ValueError("Expected a self-contained script")
        if tag in ("a", "img"):
            link = attrs.get("href") or attrs.get("src")
            if link:
                if tag == "img" and urlsplit(link).netloc:
                    raise ValueError(f"Remote asset {link}")
                self.links.append(link)


def verify(root, reading=False):
    root = root.resolve()
    folder = root / "paper"
    contents = {}
    if not reading:
        manifest = json.loads((folder / "assets/readers.json").read_text(encoding="utf-8"))
        for name, digest in manifest.items():
            if hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest:
                raise ValueError(f"Changed {name}. Update the offline reader with make -C paper readers")
    paths = [*folder.glob("*.md"), *folder.glob("*.html"), folder / "data/README.md"]
    if (root / "index.html").is_file():
        paths.append(root / "index.html")
    if not reading:
        paths.append(root / "README.md")
    for path in paths:
        raw = path.read_text(encoding="utf-8")
        parser = Markup()
        if path.suffix == ".md":
            parser.links = re.findall(r"\]\(([^)]+)\)", raw)
            parser.keys = set(re.findall(r'<a name="([^"]+)"></a>', raw))
        else:
            parser.feed(raw)
            parser.close()
        contents[path] = parser
    count = 0
    for path, parser in contents.items():
        for ref in parser.links:
            url = urlsplit(ref)
            if url.scheme in ("http", "https"):
                continue
            target = (path.parent / unquote(url.path)).resolve() if url.path else path
            if url.scheme or url.netloc or root not in target.parents or not target.exists():
                raise ValueError(f"Missing or out-of-package link in {path.name} → {ref}")
            if url.fragment and target in contents and unquote(url.fragment) not in contents[target].keys:
                raise ValueError(f"Unresolved anchor in {path.name} → {ref}")
            count += 1
    for lang in ("en", "ja"):
        md = folder / f"report-{lang}.md"
        article = contents[folder / f"read-{lang}.html"]
        if not contents[md].keys <= article.keys:
            raise ValueError(f"Missing HTML anchors for {lang}")
        raw = md.read_text(encoding="utf-8")
        expected = dict(img=len(re.findall(r"^!\[", raw, re.M)),
                        table=len(re.findall(r"^\| ---", raw, re.M)),
                        math=len(re.findall(r"\$\$\n[^$]+?\n\$\$|\$[^$\n]+\$", raw)))
        if article.totals != expected:
            raise ValueError((lang, expected, article.totals))
    print(f"Verified {count:,} local links, assets and anchors across {len(paths)} files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--reading", action="store_true", help="inspect a reading-only bundle")
    args = parser.parse_args()
    verify(args.root, args.reading)
