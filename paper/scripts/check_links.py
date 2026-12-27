#!/usr/bin/env python3
"""Verify the linked editions locally, including offline HTML anchors and assets."""
import argparse
import hashlib
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit
import xml.etree.ElementTree as ET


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


def check_formulas(html, source, lang):
    # An invalid script can occupy space in one browser and fail in another.
    # Check the actual MathML tree and its original TeX, before opening a browser.
    arity = dict(mfrac=2, mroot=2, msub=2, msup=2, msubsup=3, munder=2, mover=2, munderover=3)
    parts = re.findall(r"\$\$\n([^$]+?)\n\$\$|\$([^$\n]+)\$", source)
    expressions = re.findall(r"<math\b.*?</math>", html, re.S)
    if len(expressions) != len(parts):
        raise ValueError(f"{lang}: Markdown and MathML counts differ")
    for i, (markup, (block, inline)) in enumerate(zip(expressions, parts), 1):
        math = ET.fromstring(markup)
        tex = math.find(".//{*}annotation[@encoding='application/x-tex']")
        if tex is None or tex.text != (block or inline):
            raise ValueError(f"{lang} formula {i}: TeX annotation differs from Markdown")
        for element in math.iter():
            name = element.tag.rsplit("}", 1)[-1]
            if name == "merror" or (name in arity and len(element) != arity[name]):
                raise ValueError(f"{lang} formula {i}: invalid <{name}> in {tex.text}")
    return len(expressions)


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
        path = folder / f"read-{lang}.html"
        article = contents[path]
        if not contents[md].keys <= article.keys:
            raise ValueError(f"Missing HTML anchors for {lang}")
        raw = md.read_text(encoding="utf-8")
        expected = dict(img=len(re.findall(r"^!\[", raw, re.M)),
                        table=len(re.findall(r"^\| ---", raw, re.M)),
                        math=check_formulas(path.read_text(encoding="utf-8"), raw, lang))
        if article.totals != expected:
            raise ValueError((lang, expected, article.totals))
    print(f"Verified {count:,} local links, assets and anchors across {len(paths)} files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--reading", action="store_true", help="inspect a reading-only bundle")
    args = parser.parse_args()
    verify(args.root, args.reading)
