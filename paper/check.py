#!/usr/bin/env python3
"""Check the typeset report against its source and the numerical examples."""
import csv
from itertools import combinations
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STEM = HERE / "build/pqc-network-proofs-ja"
PDF = STEM.with_suffix(".pdf")


def read(path):
    return path.read_text(encoding="utf-8")


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def poppler(tool, *args):
    return subprocess.check_output([tool, *args], encoding="utf-8")


def rows(stem):
    with (ROOT / "examples" / f"{stem}-results.csv").open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def data_rows(source, label):
    """Return the non-heading rows of a named table."""
    body = source.split(r"\label{tab:" + label + "}", 1)[1]
    body = body.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    return [[c.strip() for c in ln.strip().removesuffix(r"\\").split("&")]
            for ln in body.splitlines() if "&" in ln]


def numbers(cells):
    return [int(n.replace(",", "")) for cell in cells
            for n in re.findall(r"[0-9][0-9,]*", cell)]


def check_evidence(tex):
    data = rows("algorithm")
    base = {r["profile"]: r for r in data if r["intermediates"] == "0"
            and r["quic_variant"] == "X25519MLKEM768"}
    require(len(base) == 17, "Unexpected profile catalogue")
    sizes = {r[0].split("（")[0]: numbers(r[1:]) for r in data_rows(tex, "sizes")}
    cases = {r[0]: r[1:] for r in data_rows(tex, "case")}
    pool = set()
    for key, row in base.items():
        name = key.replace("-SHAKE-", "-").replace("-SHA2-", "-")
        pk, sig = int(row["public_key_B"]), int(row["signature_B"])
        lengths = [pk, sig]
        for cap, col in [(4096, "basic"), (65535, "extended")]:
            for dual in (False, True):
                hops = (cap - (55 if dual else 52)) // (sig + (122 if dual else 28))
                keycol = f"bgp_{col}" + ("_dual" if dual else "") + "_hops"
                require(hops == int(row[keycol]), f"{key} disagrees with CSV on {keycol}")
                lengths.append(hops)
        require(sizes[name] == lengths, f"Wrong capacity row for {name}")
        single, pair = 2052 + 8 * (sig + 28), 2055 + 8 * (sig + 122)
        if single <= 65535 and row["draft"] == "false":
            pool.add(key)
        if name in cases:
            batch = "1拠点" if pair <= 65535 else "3拠点" if single <= 65535 else "不可"
            require(cases[name] == [f"{single:,}", f"{pair:,}", batch,
                                    "可" if pair <= 65535 else "不可"], f"Wrong case for {name}")

    ml = {n for n in pool if n.startswith("ML-")}
    slh = pool - ml
    require((len(ml), len(slh)) == (3, 2), "Wrong number of eligible profiles")
    family = [ml, slh]
    mixed = family + [pool - {m, s} for m in ml for s in slh]
    scenarios = [[pool], [pool - {a} for a in pool], family, mixed]
    thresholds = []
    for survivors in scenarios:
        b = min(map(len, survivors))
        planned = min(k for k in range(len(pool)+1) for core in combinations(pool, k)
                      if all(set(core) & d for d in survivors))
        guaranteed = min(k for k in range(16) if 3 * (15 - k) < b)
        thresholds.append([b, planned, 15, guaranteed, 15])
    require([numbers(r[1:]) for r in data_rows(tex, "quota")] == thresholds[:3],
            "Mismatch in three-site quotas")
    require(thresholds[-1] == [2, 3, 15, 15, 15] and len(mixed) == 8,
            "Overlapping withdrawal example changed")
    dns = [numbers(r[1:]) for r in data_rows(tex, "dns")]
    a, b, c = (base[k] for k in ("ML-DSA-44", "ML-DSA-65", "SLH-DSA-SHA2-192f"))
    # Two-byte owner pointers, ten-byte record header, 13-byte signer name.
    new_ksk = 2 + 10 + 4 + int(b["public_key_B"])
    new_rrsig = 2 + 10 + 18 + 13 + int(b["signature_B"])
    overlap = int(a["dns_key_B"]) + new_ksk + new_rrsig
    require(dns[0] == [int(a["dns_key_B"]), overlap, int(b["dns_key_B"]), 8192],
            "Mixed DNSKEY response mismatch")
    require(dns[1] == [int(c["dns_key_B"]), int(c["dns_rollover_B"]), int(c["dns_key_B"]), 65535],
            "SLH DNSKEY response mismatch")
    require([int(a[k]) for k in ("client_hello_B", "received_B", "sent_B",
                                 "extra_received_B", "extra_hello_B")] == [1506, 2550, 8476, 276, 1067],
            "QUIC flight mismatch")
    flight = read(HERE / "figures/quic.tex")
    for size in [1506, 2422, 2572, 2573]:
        full, last = divmod(size, 1350 - 64)
        total = full * 1350 + (max(1200, last + 64) if last else 0)
        require(re.search(rf"\{{{size:,}\}}/\d+/\{{[\d,]+\}}/\{{{total:,}\}}", flight),
                f"Wrong QUIC padding for {size}")
    ike = [[int(r[k]) for k in ("auth_inner_B", "auth_count_per_direction", "max_count", "datagrams")]
           for r in rows("ikev2") if r["kem"] == "ML-KEM-768"]
    require(ike == [numbers(r[1:]) for r in data_rows(tex, "ike")], "IKEv2 table mismatch")
    methods = {r["method"]: [int(r[k]) for k in ("init_payload_B", "reply_payload_B")]
               for r in rows("ssh")}
    low, high = (methods[k] for k in ("sntrup761x25519-sha512", "mlkem768x25519-sha256"))
    require([numbers(r[1:]) for r in data_rows(tex, "ssh")] ==
            [low, high, [y-x for x, y in zip(low, high)]], "SSH table mismatch")
    print("Verified 17 profiles, BGPsec budgets, withdrawal scenarios, DNSSEC, QUIC, IKEv2 and SSH.")


def main():
    log = read(STEM.with_suffix(".log"))
    bad = re.findall(r"^.*(?:Warning:|Overfull |Missing character|undefined references|Fatal error).*$",
                     log, re.MULTILINE)
    require(not bad, "\n".join(bad[:12]))
    tex = "\n".join(read(p) for p in sorted((HERE / "sections").glob("*.tex")))
    figures = re.findall(r"\\input\{figures/([^}]+)\}", tex)
    require(set(figures) == {p.stem for p in (HERE / "figures").glob("*.tex")}
            and len(figures) == tex.count(r"\begin{figure}"), "Figure inventory mismatch")
    for name in figures:
        fig = read(HERE / f"figures/{name}.tex")
        require(fig.count(r"\begin{tikzpicture}") == 1 and r"\includegraphics" not in fig,
                f"Expected a native TikZ figure in {name}")
    bib = read(HERE / "references.bib")
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.MULTILINE)
    cites = {c.strip() for group in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", tex)
             for c in group.split(",")}
    require(cites == set(keys) and len(keys) == len(cites), f"Check references {cites ^ set(keys)}")
    body = poppler("pdftotext", "-layout", PDF, "-")
    require(not re.search(r"\?\?|�|付録\s*付録", body), "Unresolved text or duplicate appendix prefix")
    require(len(poppler("pdfimages", "-list", PDF).splitlines()) == 2, "Unexpected raster image")
    fonts = poppler("pdffonts", PDF).splitlines()[2:]
    require(fonts and all(r.split()[-5] == "yes" for r in fonts), "Missing embedded font")
    urls = poppler("pdfinfo", "-url", PDF)
    revision = re.search(r"\\newcommand\{\\Revision\}\{([a-f0-9]{40})\}", read(HERE / "metadata.tex"))[1]
    links = re.findall(r"\\src\{([^}]+)\}\{([^}]+)\}\{(\d+)\}", tex)
    for path, decl, line in links:
        name = f"NetworkPQC/{path}.lean"
        require(f"/blob/{revision}/{name}#L{line}" in urls, f"Missing PDF link to {decl}")
        if (ROOT / "NetworkPQC").is_dir():
            src = read(ROOT / name).splitlines()
            require(re.match(rf"^(?:theorem|lemma|def) {re.escape(decl)}\b", src[int(line)-1]),
                    f"Check source revision and line {line} for {name} {decl}")
    require(links and not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", read(HERE / "Checks.lean")),
            "Check the supplement and theorem links")
    print(f"{body.count(chr(12))} pages, {len(figures)} TikZ figures, "
          f"{tex.count(chr(92)+'begin{table}')} tables, {len(keys)} references, {len(links)} proof links.")
    check_evidence(tex)


if __name__ == "__main__":
    main()
