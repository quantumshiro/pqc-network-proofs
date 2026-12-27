#!/usr/bin/env python3
"""Publish white-backed, high-resolution Markdown companions to the native TikZ figures."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

PAPER = Path(__file__).resolve().parents[1]
BUILD = PAPER / "build"
ASSETS = PAPER / "assets"
INVENTORY = ASSETS / "figures.json"
DPI = 220


def sources(lang):
    source_dir = PAPER / ("en" if lang == "en" else "") / "figures"
    return sorted(source_dir.glob("*.tex"))


def wrapper(lang, files):
    cls = (r"\documentclass[11pt,a4paper]{article}\def\EnglishPaper{1}"
           if lang == "en" else r"\documentclass[10pt,a4paper]{ltjsarticle}")
    pages = [r"\input{" + f.relative_to(PAPER).as_posix() + r"}"
             for f in files]
    return "\n".join([cls, r"\usepackage[margin=20mm]{geometry}", r"\input{style}",
                      r"\usepackage[active,tightpage]{preview}",
                      r"\PreviewEnvironment{tikzpicture}", r"\setlength\PreviewBorder{5pt}", r"\begin{document}",
                      *pages, r"\end{document}", ""])


def render(lang):
    files = sources(lang)
    BUILD.mkdir(parents=True, exist_ok=True)
    tex = BUILD / f"figures-{lang}.tex"
    tex.write_text(wrapper(lang, files), encoding="utf-8")
    cmd = ["lualatex", "-interaction=nonstopmode", "-file-line-error", "-halt-on-error",
           "-output-directory=build", str(tex.relative_to(PAPER))]
    log = subprocess.run(cmd, cwd=PAPER, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    if log.returncode or re.search(r"Missing character|Overfull |LaTeX Warning:", log.stdout):
        raise SystemExit(log.stdout[-3500:])
    pdf = tex.with_suffix(".pdf")
    pages = re.search(r"Pages:\s*(\d+)", subprocess.check_output(["pdfinfo", pdf], text=True))
    if not pages or int(pages[1]) != len(files):
        raise SystemExit(f"Expected one page per graphic in {pdf}")
    (ASSETS / lang).mkdir(parents=True, exist_ok=True)
    for i, src in enumerate(files, 1):
        output = ASSETS / lang / src.stem
        subprocess.run(["pdftocairo", "-singlefile", "-png", "-r", str(DPI), "-f", str(i),
                        "-l", str(i), pdf, output], check=True)


def inventory():
    def digest(data):
        return hashlib.sha256(data).hexdigest()

    result = {"dpi": DPI, "style": digest((PAPER / "style.tex").read_bytes())}
    for lang in ("en", "ja"):
        figures = {}
        files = sources(lang)
        for src in files:
            png = ASSETS / lang / (src.stem + ".png")
            data = png.read_bytes()
            width, height = struct.unpack(">II", data[16:24])
            if data[:8] != b"\x89PNG\r\n\x1a\n" or width < 800 or height < 100:
                raise SystemExit(f"Check graphic size and format of {png}")
            figures[src.stem] = {"source": digest(src.read_bytes()), "png": digest(data),
                                 "width": width, "height": height}
        result[lang] = {"preamble": digest(wrapper(lang, files).encode()), "figures": figures}
    return json.dumps(result, indent=2, sort_keys=True) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="rebuild PNGs and their manifest")
    args = parser.parse_args()
    if args.write:
        for lang in ("en", "ja"):
            render(lang)
        INVENTORY.write_text(inventory(), encoding="utf-8")
    if inventory() != INVENTORY.read_text(encoding="utf-8"):
        raise SystemExit("TikZ or PNG files changed. Run make -C paper figures")
    print(f"Verified {len(sources('en')) + len(sources('ja'))} TikZ sources and their Markdown images.")


if __name__ == "__main__":
    main()
