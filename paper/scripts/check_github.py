#!/usr/bin/env python3
"""Compare the published GitHub Markdown and formulas with the local reports.

This opt-in check only reads from the public repository. No local file is
uploaded. Run after publishing a change to the Markdown editions.
"""
import argparse
from html import unescape
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

PAPER = Path(__file__).resolve().parents[1]
REPO = "quantumshiro/pqc-network-proofs"


def fetch(path, kind):
    mime = "application/vnd.github." + kind
    return subprocess.check_output(
        ["gh", "api", "-X", "GET", f"repos/{REPO}/{path}", "-H", "Accept: " + mime]
    ).decode("utf-8")


def check(name, source, markup):
    # Preserve both the math mode and the exact TeX input. CommonMark can
    # consume punctuation escapes and even one of two adjacent backslashes.
    expressions = re.findall(r"\$\$\n[^$]+?\n\$\$|\$[^$\n]+\$", source)
    if sum(expr.count("$") for expr in expressions) != source.count("$"):
        raise ValueError(f"{name}: unmatched math delimiter")
    rendered = [unescape(t) for t in re.findall(
        r"<math-renderer\b[^>]*>(.*?)</math-renderer>", markup, re.S)]
    for i, (want, got) in enumerate(zip(expressions, rendered), 1):
        if got.startswith("$$") and got.endswith("$$"):
            # GitHub may double the whitespace between the display
            # delimiters and the body. Leave row delimiters untouched.
            got = "$$\n" + got[2:-2].strip() + "\n$$"
        if want != got:
            raise ValueError(f"{name}: GitHub changed expression {i}: {want!r} -> {got!r}")
    if len(rendered) != len(expressions):
        raise ValueError(f"{name}: {len(rendered)} rendered formulas, expected {len(expressions)}")
    anchors = set(re.findall(r'<a name="([^"]+)"></a>', source))
    found = set(re.findall(r'\b(?:name|id)="user-content-([^"]+)"', markup))
    if anchors - found:
        raise ValueError(f"{name}: missing anchors {sorted(anchors - found)}")
    images = len(re.findall(r"!\[[^\]]*\]\(", source))
    tables = len(re.findall(r"^\|\s*:?-{3}", source, re.M))
    if len(re.findall(r"<img\b", markup)) != images or markup.count("<table") != tables:
        raise ValueError(f"{name}: figure or table count mismatch")
    print(f"{name}: {len(rendered)} formulas, {len(anchors)} anchors, {images} figures, {tables} tables.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="main", help="GitHub revision to compare")
    args = parser.parse_args()
    sha = json.loads(fetch("commits/" + quote(args.ref, safe=""), "v3+json"))["sha"]
    print("Published Markdown at", sha)
    for lang in ("en", "ja"):
        name = f"report-{lang}.md"
        path = f"contents/paper/{name}?ref={sha}"
        local = (PAPER / name).read_text(encoding="utf-8")
        if fetch(path, "raw+json") != local:
            raise ValueError(f"{name}: the published and local Markdown sources differ")
        check(name, local, fetch(path, "html+json"))


if __name__ == "__main__":
    main()
