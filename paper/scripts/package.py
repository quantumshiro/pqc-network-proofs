#!/usr/bin/env python3
"""Produce two deterministic, unpack-and-open bundles. No Git or TeX metadata is copied."""
import hashlib
import os
from pathlib import Path
import re
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from check_links import verify

PAPER = Path(__file__).resolve().parents[1]
ROOT = PAPER.parent
OUT = ROOT / "output"
URL = "https://github.com/quantumshiro/pqc-network-proofs"
NAME = "pqc-network-proofs"

# Deliberate selection. Exclude local build products, tool caches, git
# metadata, user-specific settings and the package output itself.
COMMON = (
    "paper/report-*.md", "paper/review-*.md", "paper/*.html",
    "paper/*.lean", "paper/README.md", "paper/assets/*.json",
    "NetworkPQC/Threshold/KnownSigners.lean", "NetworkPQC/Threshold/Completions.lean", "Tools/Adoption.lean",
    "paper/assets/*/*.png", "paper/data/*.csv", "paper/data/*.json",
    "paper/data/README.md", "paper/references.bib",
    "paper/scripts/*_study.py", "paper/scripts/check_rows.py", "paper/scripts/make_plan.py", "docs/*-lab.html", "docs/migration-waves.md",
    "examples/*.csv", "examples/*.json", "output/pdf/pqc-network-proofs-*.pdf",
)
SOURCES = (
    "README.md", "NetworkPQC.lean", "NetworkPQC/**/*.lean",
    "lakefile.toml", "lake-manifest.json", "lean-toolchain", ".gitignore",
    "Tools/*.lean", "Tests/*.lean", "examples/*.lean", "docs/*.md",
    "scripts/*.py", "scripts/*.cjs",
    "paper/.gitignore", "paper/Makefile", "paper/check.py",
    "paper/*.tex", "paper/sections/*.tex", "paper/figures/*.tex",
    "paper/en/*.tex", "paper/en/sections/*.tex", "paper/en/figures/*.tex",
    "paper/package*.json", "paper/scripts/*.py", "paper/scripts/*.cjs", "paper/scripts/*.css",
)


def front_page():
    text = (PAPER / "index.html").read_text(encoding="utf-8")
    def link(match):
        target = match[1]
        if target.startswith("https:"):
            return match[0]
        if target.startswith("../"):
            return 'href="' + target[3:] + '"'
        return 'href="paper/' + target + '"'
    text = re.sub(r'href="([^"]+)"', link, text)
    return text.replace('.href="review-"', '.href="paper/review-"').encode("utf-8")


def reading_note(name, data, names):
    # Source links in this compact edition remain accessible online. All
    # manuscript and data links are retained verbatim for offline use.
    if name not in ("paper/README.md", "docs/migration-waves.md", "paper/review-en.md", "paper/review-ja.md"):
        return data
    notice = (
        "> This reading bundle includes the results and examples. "
        "Use the [full checkout](" + URL + ") for builds and proof replay. "
        "閲覧版です。ビルドと証明の再検査にはリポジトリ一式をお使いください。\n\n")
    if name.startswith("paper/review-"):
        notice = ""

    def resolve(match):
        ref = match[1]
        if ref.startswith(("http:", "https:", "#")):
            return match[0]
        local = (ROOT / name).parent / ref.split("#", 1)[0]
        key = local.resolve().relative_to(ROOT).as_posix()
        if key in names or any(p.startswith(key+"/") for p in names):
            return match[0]
        kind = "tree" if local.is_dir() else "blob"
        anchor = "#" + ref.split("#", 1)[1] if "#" in ref else ""
        return "](" + URL + f"/{kind}/main/{key}{anchor})"
    return (notice + re.sub(r"\]\(([^)]+)\)", resolve, data.decode("utf-8"))).encode("utf-8")


def pack(kind):
    reading = kind == "md"
    names = set()
    for pattern in COMMON + (() if reading else SOURCES):
        files = [p for p in ROOT.glob(pattern) if p.is_file()]
        if not files:
            raise FileNotFoundError(pattern)
        for p in files:
            if p.is_symlink() or ROOT not in p.resolve().parents:
                raise ValueError(p)
            names.add(p.relative_to(ROOT).as_posix())
    data = {name: (ROOT / name).read_bytes() for name in names}
    if reading:
        data = {n: reading_note(n, v, names) for n, v in data.items()}
    data["index.html"] = front_page()
    data["SHA256SUMS"] = "".join(f"{hashlib.sha256(data[n]).hexdigest()}  {n}\n"
                                  for n in sorted(data)).encode("utf-8")
    folder = NAME + "-" + kind
    archive = OUT / (folder + ".zip")
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        partial = Path(tmp) / "package.zip"
        with ZipFile(partial, "w") as z:
            for name in sorted(data):
                entry = ZipInfo(folder + "/" + name, date_time=(2026, 12, 28, 0, 0, 0))
                entry.create_system = 3
                entry.external_attr = (0o100755 if name.endswith(".py") and
                                       data[name].startswith(b"#!") else 0o100644) << 16
                z.writestr(entry, data[name], compress_type=ZIP_DEFLATED, compresslevel=9)
        with ZipFile(partial) as z:
            if z.testzip() is not None:
                raise ValueError(f"Damaged ZIP {kind}")
            z.extractall(tmp)
        extracted = Path(tmp) / folder
        for line in (extracted / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            digest, member = line.split("  ", 1)
            if hashlib.sha256((extracted / member).read_bytes()).hexdigest() != digest:
                raise ValueError(member)
        verify(extracted, reading)
        os.replace(partial, archive)
    print(f"Verified {archive.name} ({len(data)} files, {archive.stat().st_size:,} bytes)")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    for edition in ("md", "tex"):
        pack(edition)
