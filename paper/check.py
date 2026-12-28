#!/usr/bin/env python3
"""Check the typeset report against its source and the numerical examples."""
import csv
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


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


def check_signature(base, pool, survives, cells, first_row):
    """Recover the structural signature independently by removing additions in every order."""
    shares = [Fraction(passing, total) for total, passing in cells]
    tail = shares[::-1]
    signature = [x - y for x, y in zip(tail, tail[1:])]
    first_loss = [0] * len(pool)
    for order in permutations(sorted(pool)):
        # At each step the retained set still has to tolerate any single
        # signing outage, including one among the confirmed signers.
        step = next(i for i in range(1, len(order) + 1) if not survives(order[i:]))
        first_loss[step - 1] += 1
    require(tail[0] == 1 and tail[-1] == 0 and
            signature == [Fraction(n, sum(first_loss)) for n in first_loss],
            "The withdrawal orders disagree with the signature from placement counts")
    def check_vectors(path, *vectors):
        source = read(path)
        for vector in vectors:
            literal = "(" + ",".join(map(str, vector)) + ")"
            require(literal in source, f"Check {literal} in {path}")
    if first_row:
        check_vectors(base / "sections/comparisons.tex", shares, tail, signature, first_loss)
    check_vectors(HERE / "data/README.md", signature, first_loss)
    print(f"Verified signature from {sum(first_loss)} withdrawal orders, first losses {first_loss}.")


def check_known_signers(base):
    """Count placements directly, without a cut or a probability model."""
    surveys = json.loads(read(ROOT / "examples" / "known-signers.json"))
    require([s["signed"] for s in surveys] == [[1, 4], [2, 4]], "Known signers changed")
    counts = []
    for survey in surveys:
        known = set(survey["signed"])
        pool = set(survey["installed"]) - known
        requested = survey["demands"]
        require(survey["losses"] == 1 and len(pool) == 4 and
                survey["policies"] == [[6, "pqOnly"]] and len(requested) == 1 and
                requested[0]["receiver"] == 6 and requested[0]["paths"] == [[1, 2], [1, 3], [4]],
                "Check the six-AS example")
        def survives(extra):
            active = known | set(extra)
            return all(any(set(path) <= active - {lost} for path in requested[0]["paths"])
                       for lost in active)
        cells = []
        for m in range(len(pool) + 1):
            results = [survives(extra) for extra in combinations(sorted(pool), m)]
            cells.append((len(results), sum(results)))
        check_signature(base, pool, survives, cells, first_row=not counts)
        counts.append(cells)
    computed = []
    for m, ((n, a), (k, b)) in enumerate(zip(*counts)):
        require(n == k, "Different completion counts")
        computed.append(f"{m}/{n}/{a}/{b}")
    fig = read(base / "figures/known.tex")
    require("in {" + ",".join(computed) + "}" in fig, "Incorrect count in the known-signers figure")
    for row, expected in zip(counts, [3, 4]):
        require(next(m for m, (total, hit) in enumerate(row) if hit) == 1 and
                next(m for m, (total, hit) in enumerate(row) if hit == total) == expected,
                "Incorrect minimum additions in the six-AS survey")
    print("Verified all 32 signer completions and all single outages in the six-AS example.")
    curves = list(csv.DictReader(read(HERE / "data/shares.csv").splitlines()))
    require([int(r["extra"]) for r in curves] == list(range(303)), "Missing extra count")
    entries = []
    for basis in (5000, 7500, 9000, 9500, 9900, 9990, 10000):
        thresholds = [next(int(r["extra"]) for r in curves
                           if int(r[key])*10000 >= basis*int(r["total"]))
                      for key in ("either", "one", "both")]
        entries.append("/".join([f"{basis/100:g}", *map(str, thresholds)]))
    figure = read(base / "figures/shares.tex")
    require("in {" + ",".join(entries) + "}" in figure, "Check the target table in the share plot")
    require(figure.count("samples=303") == 2 and "302/301" in figure,
            "Check pool size in the placement plot")
    print("Verified all 21 target counts in the 1,000-AS figure against shares.csv.")


def check_probability(base, tex):
    """Compare the table, both axes of the plot and all four decisions with exact weights."""
    records = list(csv.DictReader(read(HERE / "data/probability.csv").splitlines()))
    data = {(r["order"], r["outage"], int(r["extra"])): r for r in records}
    require(len(data) == len(records) == 20, "Expected 20 rollout and outage scenarios")
    chart = read(base / "figures/probability.tex")

    def fraction(r, column):
        key = "order_weight" if column == "passing" else "joint_weight"
        return Fraction(int(r[column + "_weight"]), int(r[key]))

    def percent_cell(value):
        return Fraction(value.removesuffix(r"\%")) / 100

    def curve(order, measure="available", outage="independent"):
        return [fraction(data[order, outage, m], measure) for m in range(5)]

    table = data_rows(tex, "probability")
    require(len(table) == 5 and all(len(row) == 6 for row in table), "Probability table size")
    for j, order in enumerate(("uniform", "weighted")):
        for m, row in enumerate(table):
            r = data[order, "independent", m]
            endpoints = [percent_cell(s) for s in row[-1].split("--")]
            require(int(row[0]) == m and Fraction(row[1+j].strip("$")) == fraction(r, "passing")
                    and percent_cell(row[3+j]) == fraction(r, "available")
                    and endpoints[0] == fraction(r, "lower") and endpoints[-1] == fraction(r, "upper"),
                    f"Probability table, {order}, m={m}")
        # Both the line coordinates and the point markers encode percentage points above 99%.
        line = next(s for s in chart.splitlines() if "(0,0)--(1," in s
                    and ("Accent" if j == 0 else "Deep") in s)
        points = [(int(m), Fraction(y)) for m, y in re.findall(r"\((\d),([\d.]+)\)", line)]
        require(points == list(enumerate(100 * a - 99 for a in curve(order))), "Availability curve")
        marks = ",".join(m + "/" + y for m, y in re.findall(r"\((\d),([\d.]+)\)", line))
        require("in {" + marks + "}" in chart, "Availability markers")
        target = Fraction(9975, 10000)
        require(next(i for i, a in enumerate(curve(order)) if a >= target) == 2 - j
                and next(i for i, a in enumerate(curve(order, "lower")) if a >= target) == 3
                and max(curve(order, "upper", "shared")) < target, "Availability thresholds")
    require(r"99.75\%" in chart and r"25/33" in tex and r"99.76\%" in tex, "Inverted target")
    print("Verified five probability rows, both plotted curves and all four rollout decisions.")


def check_evidence(tex, lang):
    data = rows("algorithm")
    base = {r["profile"]: r for r in data if r["intermediates"] == "0"
            and r["quic_variant"] == "X25519MLKEM768"}
    require(len(base) == 17, "Unexpected profile catalogue")
    sizes = {r[0].split("（")[0].split(" (")[0]: numbers(r[1:]) for r in data_rows(tex, "sizes")}
    cases = {r[0]: r[1:] for r in data_rows(tex, "case")} if lang == "ja" else {}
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
    expected = thresholds[:3] if lang == "ja" else [[b, p, g] for b, p, _, g, _ in thresholds]
    require([numbers(r[1:]) for r in data_rows(tex, "quota")] == expected,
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
    flight = read(HERE / ("en" if lang == "en" else "") / "figures/quic.tex")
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


def check_expansion(base, tex):
    def table(name):
        return list(csv.DictReader(read(HERE / "data" / (name + ".csv")).splitlines()))

    # Every displayed quota uses the certified threshold, including the
    # 1000-fold scale-up. The earlier stage must miss the exact target.
    records = table("scale")
    counts = {}
    for row in records:
        top, bottom = (25, 33) if row["outage_coupling"] == "product" else (1247, 1250)
        n = int(row["group_size"])
        key = (n, row["group_law"], row["outage_coupling"], row["requirement"], row["plan"])
        before, at, den = (int(row[k]) for k in ("before_num", "at_num", "den"))
        require(before*bottom < top*den <= at*bottom, "Uncertified threshold " + str(key))
        counts[key] = int(row["minimum"])
    require(len(records) == len(counts) == 72, "Two-group table size")
    menus = ["either", "first", "both"]
    plans = ["G", "GH", "H"]
    expected = [(i, p, counts[151, "product", "product", c, p], counts[151, "all", "product", c, p])
                for i, (c, p) in enumerate((c, p) for c in menus for p in plans)]
    chart = read(base / "figures/scale.tex")
    points = [(int(i), p, int(low), int(high)) for i, p, low, high in
              re.findall(r"(\d+)/(GH|G|H)/(\d+)/(\d+)", chart)]
    require(points == expected, "Scale chart")
    wide = [[counts[151000, "product", "product", c, p] for p in plans]
            + [counts[151000, "all", "product", c, "GH"]] for c in menus]
    require([numbers(row[1:]) for row in data_rows(tex, "scale")] == wide, "Million-AS table")
    compact = json.loads(read(HERE / "data/groups-results.json"))[1]
    require((compact["numerator"] + "/" + compact["denominator"]) in tex and
            all(f"{int(m):,}" in tex for m in compact["minimum"].values()), "Compact AS counts")

    services = {int(r["services"]): r for r in table("services")}
    plot = read(base / "figures/services.tex")
    def percentage(d, field):
        return Fraction(int(services[d][field + "_pct_1e6"]), 1000000)

    points = [(int(Fraction(x)*1000), Fraction(y)) for x, y in
              re.findall(r"\(([\d.]+),([\d.]+)\)", plot.split(" coordinates {", 1)[1].split("};", 1)[0])]
    require(points == [(d, percentage(d, "product")) for d in [1] + list(range(1000, 10001, 1000))],
            "Simultaneous coverage curve")
    examples = [(int(d.replace(",", "")), Fraction(ind), Fraction(lo))
                for d, ind, lo in re.findall(r"\d+/\{([\d,]+)\}/([\d.]+)/([\d.]+)", plot)]
    require(examples == [(d, percentage(d, "product"), percentage(d, "lower"))
                         for d in (25, 26, 1000, 10000, 111111)], "Service examples")
    last = 111111
    require(int(services[last]["allowed_failures_999"]) == 111, "Failure allowance")
    endpoints = [[Fraction(x.replace(r"\%", "")) for x in row[1:]]
                 for row in data_rows(tex, "coverage")]
    require(endpoints == [[percentage(last, a), percentage(last, b)] for a, b in
                          [("lower", "upper"), ("coverage_min", "coverage_max"), ("upper", "upper")]],
            "Coverage target intervals")

    bits, intervals = [], []
    for row in table("responses"):
        bits.append("".join(row["v"+a+b] for a in "01" for b in "01"))
        intervals.append(tuple(int(row[key + "_pct"]) for key in ("minimum", "product", "maximum")))
    require(bits == [row[3] for row in data_rows(tex, "response")], "Protocol truth tables")
    bars = re.findall(r"\d+/\{[^}]+\}/(\d+)/(\d+)/(\d+)", read(base / "figures/response.tex"))
    require(intervals == [tuple(map(int, r)) for r in bars], "Protocol interval figure")

    shared = {(r["event"], int(r["checks"])): r for r in table("shared")}
    names = ["DNSSEC", "TLS", "QUIC", "IKEv2", "SSH", "SSH-reserve"]
    require(len(shared) == 49, "Shared-input row count")
    seen = [[Fraction(value) for value in row[1:]] for row in data_rows(tex, "shared")]
    fields = ("separate", "shared", "lower", "upper")
    expected = [[Fraction(int(shared[name, 10][f + "_pct_1e6"]), 10**6) for f in fields]
                for name in names]
    require(seen == expected, "Shared-input table")
    # Check even the intermediate points that are not printed in the CSV.
    curves = re.findall(r"coordinates\s*\{([^}]+)\}", read(base / "figures/shared.tex"))
    require(len(curves) == 2, "Expected two DNSSEC curves")
    for series, fn in zip(curves, [lambda d: Fraction(2, 5)**d,
                                   lambda d: (1 + Fraction(4, 4**d))/5]):
        plotted = [(int(i), Fraction(v)) for i, v in re.findall(r"\((\d+),([\d.]+)\)", series)]
        require(plotted == [(d, Fraction(int(fn(d)*10**8 + Fraction(1, 2)), 10**6))
                            for d in range(1, 11)], "Shared-input figure")
    top = shared["BGPsec", 111111]
    p = Fraction(int(top["single_pct_1e6"]), 10**8)
    lower = 1 - 111111*(1-p)/112
    require(str(lower) in tex and f"{float(100*lower):.8f}" in tex,
            "One-million-signer share guarantee")
    for d, col in [(25, "shared"), (25, "lower"), (111111, "shared")]:
        pct = int(shared["BGPsec", d][col + "_pct_1e6"]) / 10**6
        require((f"{pct:.6f}".rstrip("0") + r"\%") in tex, f"Shared transit {d} {col}")
    print("Verified 72 boundaries, grouped paths, coverage, six protocol checks and shared inputs.")


def check_supplements():
    ignored = {"Audit", "CheckPlan", "CheckGroups"}
    proofs = {p.stem for p in HERE.glob("*.lean") if p.stem not in ignored and not p.stem.endswith("Replay")}
    inventory = read(HERE / "Makefile").split("SUPPLEMENTS := ", 1)[1].split("\nPROOF_OBJECTS", 1)[0]
    modules = inventory.replace("\\", " ").split()
    audit = read(HERE / "Audit.lean").split("let modules := [", 1)[1].split("]", 1)[0]
    require(modules == re.findall(r"`(\w+)", audit) and set(modules) == proofs
            and len(modules) == len(proofs), "Proof and audit inventories differ")
    for mod in modules:
        source = read(HERE / (mod + ".lean"))
        require(not re.search(r"\b(?:sorry|sorryAx|axiom|native_decide)\b|^\s*(?:by\s+)?admit\s*$",
                              source, re.M), f"Check the proof supplement {mod}")
    print(f"Checked inventory and proof placeholders in all {len(proofs)} supplements.")


def check_edition(lang):
    base = HERE / ("en" if lang == "en" else "")
    stem = HERE / f"build/pqc-network-proofs-{lang}"
    pdf = stem.with_suffix(".pdf")
    log = read(stem.with_suffix(".log"))
    bad = re.findall(r"^.*(?:Warning:|Overfull |Missing character|undefined references|Fatal error).*$",
                     log, re.MULTILINE)
    require(not bad, "\n".join(bad[:12]))
    tex = "\n".join(read(p) for p in sorted((base / "sections").glob("*.tex")))
    figures = re.findall(r"\\input\{(?:en/)?figures/([^}]+)\}", tex)
    require(set(figures) == {p.stem for p in (base / "figures").glob("*.tex")}
            and len(figures) == tex.count(r"\begin{figure}"), "Figure inventory mismatch")
    for name in figures:
        fig = read(base / f"figures/{name}.tex")
        require(fig.count(r"\begin{tikzpicture}") == 1 and r"\includegraphics" not in fig,
                f"Expected a native TikZ figure in {name}")
    bib = read(HERE / "references.bib")
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.MULTILINE)
    cites = {c.strip() for group in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", tex)
             for c in group.split(",")}
    require(cites == set(keys) and len(keys) == len(cites), f"Check references {cites ^ set(keys)}")
    body = poppler("pdftotext", "-layout", pdf, "-")
    require(not re.search(r"\?\?|�|付録\s*付録", body), "Unresolved text or duplicate appendix prefix")
    require(len(poppler("pdfimages", "-list", pdf).splitlines()) == 2, "Unexpected raster image")
    fonts = poppler("pdffonts", pdf).splitlines()[2:]
    require(fonts and all(r.split()[-5] == "yes" for r in fonts), "Missing embedded font")
    urls = poppler("pdfinfo", "-url", pdf)
    revision = re.search(r"\\newcommand\{\\Revision\}\{([a-f0-9]{40})\}", read(HERE / "metadata.tex"))[1]
    links = re.findall(r"\\src\{([^}]+)\}\{([^}]+)\}\{(\d+)\}", tex)
    for path, decl, line in links:
        name = f"NetworkPQC/{path}.lean"
        require(f"/blob/{revision}/{name}#L{line}" in urls, f"Missing PDF link to {decl}")
        if (ROOT / "NetworkPQC").is_dir():
            src = read(ROOT / name).splitlines()
            require(re.match(rf"^(?:theorem|lemma|def) {re.escape(decl)}\b", src[int(line)-1]),
                    f"Check source revision and line {line} for {name} {decl}")
    require(links, "Missing proof links")
    md = read(HERE / f"report-{lang}.md")
    require(len(re.findall(r"^!\[", md, re.M)) == len(figures), "Missing Markdown figure")
    for target in re.findall(r"\]\((?!https?://|#)([^)]+)\)", md):
        path = target.split("#", 1)[0]
        require((HERE / path).exists(), f"Missing Markdown target {target}")
    print(f"{lang}: {body.count(chr(12))} pages, {len(figures)} TikZ figures, "
          f"{tex.count(chr(92)+'begin{table}')} tables, {len(keys)} references, {len(links)} proof links.")
    check_known_signers(base)
    check_probability(base, tex)
    check_expansion(base, tex)
    check_evidence(tex, lang)
    check_graphs(tex, lang)


def check_graphs(tex, lang):
    with (HERE / "data/lower-bounds.csv").open(encoding="utf-8") as f:
        measured = [[int(x) for x in row] for row in list(csv.reader(f))[1:]]
    totals = []
    for n in (4, 5, 6):
        group = [r for r in measured if r[0] == n]
        require([r[1] for r in group] == list(range(1, n+1)), "Bound capacities")
        require(all(r[3] == sum(r[6:9]) and r[8] == 0 and r[9] <= 1 for r in group),
                "Check the stated maximum gap in the census")
        require(all(r[3] == r[10] and r[11] == 0 for r in group), "Interval census")
        totals.append([n] + [sum(r[j] for r in group) for j in range(3, 8)])
    require([numbers(r) for r in data_rows(tex, "bounds")] == totals, "Bounds table")
    require(f"{sum(r[2] for r in measured):,}" in tex and
            f"{totals[-1][4] - totals[-1][3]:,}" in tex, "Bound summary in prose")
    with (HERE / "data/mixed-delays.csv").open(encoding="utf-8") as f:
        variable = [[int(x) for x in row] for row in list(csv.reader(f))[1:]]
    totals = []
    for n in (4, 5):
        group = [r for r in variable if r[0] == n]
        require([r[1] for r in group] == list(range(1, n+1)), "Mixed-gap capacities")
        require(all(r[4] == r[6] and r[8] == 0 and r[5] <= r[4] for r in group),
                "Interval test for heterogeneous gaps")
        totals.append([n] + [sum(r[j] for r in group) for j in range(3, 7)])
    require([numbers(r) for r in data_rows(tex, "mixed")] == totals, "Mixed-gap table")
    require(f"{sum(r[3] for r in variable):,}" in tex, "Variable-gap total in prose")
    with (HERE / "data/rollouts.csv").open(encoding="utf-8") as f:
        rows = [list(map(int, row)) for row in list(csv.reader(f))[1:]]
    require(len(rows) == 4096 and all(r[0] == i for i, r in enumerate(rows)), "Check graph ordering")
    joint = Counter((r[2], r[4]) for r in rows)
    if lang == "ja":
        hist = [[sum(r[col] == k for r in rows) for k in range(1, 5)] +
                [sum(r[col+1] for r in rows)] for col in (2, 4)]
        require([numbers(r[1:]) for r in data_rows(tex, "policy")] == hist, "Policy histograms")
    else:
        matrix = [[joint[a, b] for b in range(1, 5)] for a in range(1, 5)]
        matrix = [row+[sum(row)] for row in matrix]
        matrix.append([sum(col) for col in zip(*matrix)])
        require([numbers(r[1:]) for r in data_rows(tex, "joint")] == matrix, "Policy joint counts")
    with (HERE / "data/deadlines.csv").open(encoding="utf-8") as f:
        timed = list(csv.reader(f))[1:]
    require(len(timed) == len(rows), "Missing deadline cases")
    for r, t in zip(rows, timed):
        require(r[:2] == list(map(int, t[:2])), "Deadline assignment uses another graph")
        require(bool(r[5]) == all(t[2:]) and all(bool(x) == bool(r[5]) for x in t[2:]),
                "Changed feasibility across capacities")
        values = [int(x) for x in t[2:] if x]
        require(values == sorted(values, reverse=True), "Increasing capacity cannot delay an optimum")
    result = []
    for idx in range(2, 6):
        counts = Counter(t[idx] for t in timed)
        result.append([counts[str(h)] for h in range(7)] + [counts[""]])
    require([numbers(r[1:]) for r in data_rows(tex, "deadlines")] == result,
            "Deadline distribution differs from the paper")
    require(sum(r[2] > r[4] for r in rows) == 2396 and sum(t[3] != t[4] for t in timed) == 8,
            "Check stated counts of graphs with changed optima")
    with (HERE / "data/provisioning.csv").open(encoding="utf-8") as f:
        placement = [list(map(int, row)) for row in list(csv.reader(f))[1:]]
    require(len(placement) == len(rows), "Missing sender placement cases")
    for r, p in zip(rows, placement):
        require(r[:2] == p[:2] and p[2] & 1 == r[5] and p[3] & 1 == r[5],
                "Empty paired-sender set must match sender first")
        require(p[2] & p[3] == p[3] and p[3] & (1 << 15), "Inconsistent loss outcomes")
    hist = [[sum(r[i] == k for r in placement) for k in range(5)] for i in range(4, 8)]
    require([numbers(r[1:]) for r in data_rows(tex, "provision")] == hist, "Placement table")
    require([sum(r[i] < r[i+1] for r in placement) for i in (4, 6)] == [3546, 2718],
            "Incorrect number of graphs benefiting from targeting")
    # At z=1 a fixed order exists for all 16 placements on each acyclic graph.
    fixed = 16 * sum(r[5] for r in rows)
    adaptive = sum(bin(p[3]).count("1") for p in placement)
    comparison = tex.split(r"\label{sec:ftfvs}", 1)[1].split(r"\clearpage", 1)[0]
    require(all(f"{n:,}" in comparison for n in (16*len(rows), fixed, adaptive-fixed)),
            "Check counts for a fixed order versus an order chosen after a loss")
    for line, e in zip(data_rows(tex, "bridge"), (1656, 1657)):
        require(numbers(line[:1]) == [e], "Wrong paired-message boundary")
        fit = 55 + e + 8*(122+7856) <= 65535
        for c, (p10, p01) in zip(line[1:], [(fit, fit), (True, False), (True, fit)]):
            count = len(rows) if p01 else sum(r[5] if p10 else r[3] for r in rows)
            cell = re.search(r"\$\(([01]),([01])\)\$[,、]\s*([\d,]+)", c)
            require(cell and tuple(int(x.replace(",", "")) for x in cell.groups())
                    == (int(p10), int(p01), count), f"Policy boundary mismatch {c}")
    print("Verified policy comparison, time limits, placement and graph-by-graph consistency.")


if __name__ == "__main__":
    check_supplements()
    for language in ("ja", "en"):
        check_edition(language)
