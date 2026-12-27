#!/usr/bin/env python3
"""Cross-check Tools/Waves.lean against direct four-cell tests and subset DP.

Run python3 scripts/verify_waves.py after lake build. Add --stress N to
include a sparse N-node case with a known optimum, without enumerating it.
"""
import argparse
from itertools import combinations, product
import json
from math import inf
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CELLS = ("before", "leftOnly", "rightOnly", "after")


def rule(x, y, before=True, left_only=False, right_only=True, after=True):
    return dict(left=x, right=y, before=before, leftOnly=left_only, rightOnly=right_only, after=after)


def case(name, nodes, checks, targets=(), frozen=(), *, batch=None, early=None):
    return dict(name=name, nodes=nodes, checks=checks, feeds=[], targets=targets, frozen=frozen,
                maxBatch=len(nodes) if batch is None else batch,
                maxEarly=len(nodes) if early is None else early)


def subset(nodes, mask):
    return [x for i, x in enumerate(nodes) if mask & (1 << i)]


def scenarios():
    # Two independent mixed cells per unordered pair encode both directions.
    for n in (4, 3):
        nodes = [73, 0, 4294967295, 9][:n]
        pairs = list(combinations(nodes, 2))
        for graph in range(1 << (n * (n - 1))):
            checks = [rule(x, y, left_only=not (graph & (1 << (2 * i))),
                           right_only=not (graph & (2 << (2 * i))))
                      for i, (x, y) in enumerate(pairs)]
            for mask in (range(8) if n == 3 else [1]):
                yield case(f"graph-{n}-{graph}-{mask}", nodes, checks, subset(nodes, mask))

    for i, cells in enumerate(product((False, True), repeat=4)):
        yield case(f"pair-{i}", [4, 8], [rule(4, 8, *cells)], [8])
        yield case(f"self-{i}", [0], [rule(0, 0, *cells)], [0])
    yield case("isolated", [1, 8, 4, 3], [], [8, 3], [1])
    yield case("empty-checkpoint", [8], [], [], [8], early=0)
    yield case("multiple-failures", [4, 8], [rule(4, 8, before=False)] * 2 +
               [rule(8, 4, after=False)])
    # Duplicate tests, one isolated node, both a one-way and a two-way dependency.
    nodes = [13, 7, 5]
    for cycle, frozen, batch, early in product(range(2), range(8), range(4), range(4)):
        checks = [rule(13, 7)] * 2 + [rule(7, 13)] * cycle
        yield case(f"limits-{cycle}-{frozen}-{batch}-{early}", nodes, checks, [13],
                   subset(nodes, frozen), batch=batch, early=early)


# A second table, independent of Lean reduction and of the formula
# computing SLH-DSA signature lengths in the catalogue.
PROFILES = {
    "ML-DSA-44": (1312, 2420), "ML-DSA-65": (1952, 3309), "ML-DSA-87": (2592, 4627),
    **{f"SLH-DSA-{family}-{suffix}": lengths for family in ("SHA2", "SHAKE")
       for suffix, lengths in [
           ("128s", (32, 7856)), ("128f", (32, 17088)), ("192s", (48, 16224)),
           ("192f", (48, 35664)), ("256s", (64, 29792)), ("256f", (64, 49856))]},
    "FN-DSA-512": (897, 666), "FN-DSA-1024": (1793, 1280),
}
LEGACY = {q: f"ML-DSA-{q}" for q in (44, 65, 87)}


def sizes(feed):
    # Count the fixed header, path, blocks and per-hop fields directly.
    h, extra = feed["hops"], feed["extra"]
    dest = LEGACY.get(feed["suite"], feed["suite"])
    src = LEGACY.get(feed.get("fromSuite"), feed.get("fromSuite"))
    before = 72 if src is None else PROFILES[src][1]
    path = 47 + extra + 2 + 6 * h
    old_block = 3 + h * (20 + 2 + before)
    pq_block = 3 + h * (20 + 2 + PROFILES[dest][1])
    limit = 65535 if feed["extended"] else 4096
    dual = path + old_block + (0 if src == dest else pq_block)
    return dict(source=feed["source"], receiver=feed["receiver"], limit=limit,
                old=path + old_block, pq=path + pq_block, dual=dual,
                bridge=(src == dest or feed["dual"]) and dual <= limit)


def boundaries(link):
    base = sizes(link)
    extras = {0} | {base["limit"] - base[field] + delta
                    for field in ("old", "pq", "dual") for delta in (-1, 0, 1)}
    for extra in sorted(b for b in extras if b >= 0):
        name = "-".join(str(link.get(k)) for k in ("fromSuite", "suite", "hops", "extended", "dual"))
        s = case(f"bgp-{name}-{extra}", [64496, 64497], [], [64497])
        s["feeds"] = [dict(link, extra=extra)]
        yield s


def profiles():
    # Both sides of every byte limit for each algorithm, plus the legacy inputs.
    # Include one hop beyond even the smallest signature's extended capacity.
    for suite, ext, dual in product([*PROFILES, *LEGACY], (False, True), (False, True)):
        for h in range(1, 96 if str(suite).startswith("FN-") else 29):
            yield from boundaries(dict(source=64496, receiver=64497, hops=h, suite=suite,
                                       extended=ext, dual=dual, extra=0))
    # All ordered pairs include the unchanged case and different names with equal lengths.
    for src, dest, ext, dual in product(PROFILES, PROFILES, (False, True), (False, True)):
        yield from boundaries(dict(source=64496, receiver=64497, hops=1, suite=dest,
                                   fromSuite=src, extended=ext, dual=dual, extra=0))
    for src, dest in [(44, "ML-DSA-44"), ("ML-DSA-65", 65), (65, 87)]:
        yield from boundaries(dict(source=64496, receiver=64497, hops=3, suite=dest,
                                   fromSuite=src, extended=True, dual=False, extra=0))



def stress_case(n):
    # 0 and 1 must move together. Every other node requires 0 and may move alone.
    nodes = list(range(n))
    checks = [rule(0, 1)] + [rule(i, 0) for i in range(1, n)]
    return case(f"stress-{n}", nodes, checks, [0], nodes[2:], batch=2, early=2)


def partial_ok(valid, start, end):
    """Both endpoints are valid. Visit all nonempty submasks of the wave."""
    wave = end ^ start
    part = wave
    while part:
        if (start | part) not in valid:
            return False
        part = (part - 1) & wave
    return True


def optimum(valid, checkpoints, interleave):
    # Each entry records the least peak width of any path to this mask,
    # and of any such path already passing an eligible checkpoint.
    best = {0: (0, 0 if 0 in checkpoints else inf)}
    for end in sorted(valid - {0}):
        any_path = via_checkpoint = inf
        for start, (width, seen) in best.items():
            if start & ~end or (interleave and not partial_ok(valid, start, end)):
                continue
            step = bin(end ^ start).count("1")
            any_path = min(any_path, max(width, step))
            via_checkpoint = min(via_checkpoint, max(seen, step))
        best[end] = any_path, any_path if end in checkpoints else via_checkpoint
    return best[max(valid)]


def expect(label, got, want):
    if type(got) is not type(want) or got != want:
        raise ValueError(f"{label}: got {got!r}, expected {want!r}")


def enumerate_masks(s, waves):
    nodes = s["nodes"]
    bit = {x: 1 << i for i, x in enumerate(nodes)}

    def accepts(mask, test):
        cell = int(bool(mask & bit[test["left"]])) + 2 * bool(mask & bit[test["right"]])
        return test[CELLS[cell]]

    valid = {m for m in range(1 << len(nodes)) if all(accepts(m, r) for r in s["checks"])}
    target = sum(bit[x] for x in s["targets"])
    frozen = sum(bit[x] for x in s["frozen"])
    supersets = {m for m in valid if m & target == target}
    required = (1 << len(nodes)) - 1
    for m in supersets:
        required &= m
    points = {m for m in supersets if not (m & frozen) and bin(m).count("1") <= s["maxEarly"]}
    width, atomic = optimum(valid, points, False)
    unrestricted, interleaved = optimum(valid, points, True)

    start, partial = 0, True
    for wave in waves:
        end = start | sum(bit[x] for x in wave)
        expect("valid prefix", end in valid, True)
        partial &= partial_ok(valid, start, end)
        start = end
    expect("partial visibility without limits", partial, unrestricted < inf)
    return (width, subset(nodes, required), atomic <= s["maxBatch"],
            interleaved <= s["maxBatch"], partial)


def verify(s, report, stress):
    nodes = s["nodes"]
    expect("name", report["name"], s["name"])
    expect("population", report["population"], len(nodes))
    expected = [sizes(f) for f in s["feeds"]]
    expect("sizes", report["sizes"], expected)
    if expected:
        checks = [rule(x["source"], x["receiver"], x["old"] <= x["limit"],
                       x["bridge"], x["bridge"], x["pq"] <= x["limit"]) for x in expected]
        s = dict(s, checks=checks + s["checks"])
    for cell, key in (("before", "failedBefore"), ("after", "failedAfter")):
        expect(key, report[key], [[r["left"], r["right"]] for r in s["checks"] if not r[cell]])
    plan = report["plan"]
    if report["failedBefore"] or report["failedAfter"]:
        expect("failed endpoints", plan, None)
        return

    waves = plan["waves"]
    expect("nonempty waves", all(bool(w) for w in waves), True)
    expect("scheduled IDs", sorted(x for w in waves for x in w), sorted(nodes))
    boundary = plan["boundary"]
    expect("checkpoint range", type(boundary) is int and 0 <= boundary <= len(waves), True)
    if stress:
        # This first wave guarantees every later prefix. Either single change
        # inside it violates one of the first two tests.
        expect("stress first wave", sorted(waves[0]), [0, 1])
        width, required, possible, interleaved, partial = 2, [0, 1], True, False, False
    else:
        width, required, possible, interleaved, partial = enumerate_masks(s, waves)
    expect("width", plan["width"], width)
    expect("actual width", max(map(len, waves)), width)
    expect("required", sorted(plan["required"]), sorted(required))
    expect("checkpoint IDs", sorted(x for w in waves[:boundary] for x in w), sorted(required))
    conflicts = sorted(set(required).intersection(s["frozen"]))
    expect("conflicts", sorted(plan["conflicts"]), conflicts)
    fits = width <= s["maxBatch"] and len(required) <= s["maxEarly"] and not conflicts
    expect("schedule within limits", fits, possible)
    expect("possible", plan["possible"], possible)
    expect("partial visibility of schedule", fits and partial, interleaved)
    expect("interleaved", plan["interleaved"], interleaved)


def quotas(eligible, roles):
    """Enumerate all realizable intersections for the small example catalogues.

    Offers outside this set only fill the stated quota. No use of the
    closed form for the number of missing participant-algorithm pairs.
    """
    total = sum(not name.startswith("FN-") for name in PROFILES)
    result = dict(eligible=eligible, basic=None, oneName=None, oneFamily=None,
                  coordinatedFamily=None)
    choices = [frozenset(subset(eligible, m)) for m in range(1 << len(eligible))]
    for d in range(total + 1):
        offers = [x for x in choices if len(x) <= d <= len(x) + total - len(eligible)]
        shared = {frozenset(eligible)}
        for _ in range(roles):
            shared = {c & a for c in shared for a in offers}
        diverse = [len({a.split("-")[0] for a in c}) >= 2 for c in shared]
        tests = dict(basic=all(shared), oneName=all(len(c) > 1 for c in shared),
                     oneFamily=all(diverse), coordinatedFamily=any(diverse))
        for key, ok in tests.items():
            if ok and result[key] is None:
                result[key] = d
    return result


def comparisons():
    src = ROOT / "examples/algorithms.json"
    cases = json.loads(src.read_text(encoding="utf-8"))
    result = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--run", "Tools/Waves.lean", "--compare-json", str(src)], cwd=ROOT))
    expect("comparison count", len(result), len(cases))
    for s, row in zip(cases, result):
        expect("title", row["name"], s["name"])
        expect("roles", row["population"], len(s["nodes"]))
        expect("target profiles", [t["suite"] for t in row["trials"]], list(PROFILES))
        eligible = {"atomic": [], "interleaved": []}
        for t in row["trials"]:
            a, report = t["suite"], t["result"]
            verify(dict(s, feeds=[dict(f, suite=a) for f in s["feeds"]]), report, False)
            expect("draft", t["draft"], a.startswith("FN-"))
            if not t["draft"] and report["plan"] is not None:
                for k, flag in (("atomic", "possible"), ("interleaved", "interleaved")):
                    if report["plan"][flag]:
                        eligible[k].append(a)
        for k, names in eligible.items():
            expect(f"{s['name']} {k} quotas", row[k], quotas(names, len(s["nodes"])))
    print(f"Waves: {len(cases) * len(PROFILES)} comparisons and {len(cases) * 2} quota reports passed.")




def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stress", type=int, metavar="N", help="also check a sparse graph of N ≥ 2 nodes")
    args = parser.parse_args()
    cases = list(scenarios())
    generic = len(cases)
    cases.extend(profiles())
    count = len(cases)
    if args.stress is not None:
        if args.stress < 2:
            parser.error("--stress requires at least 2 nodes")
        cases.append(stress_case(args.stress))
    with tempfile.TemporaryDirectory(prefix="networkPQC-waves-") as tmp:
        path = Path(tmp) / "cases.json"
        path.write_text(json.dumps(cases, separators=(",", ":")), encoding="utf-8")
        reports = json.loads(subprocess.check_output(
            ["lake", "env", "lean", "--run", "Tools/Waves.lean", "--json", str(path)], cwd=ROOT))
    expect("report count", len(reports), len(cases))
    for i, (s, report) in enumerate(zip(cases, reports)):
        try:
            verify(s, report, i == count)
        except (KeyError, TypeError, ValueError) as exc:
            raise SystemExit(f"{s['name']}: {exc}") from exc
    print(f"Waves: {count} cases passed (4096 four-node graphs, 64 × 8 three-node "
          f"graph/target combinations, {generic - 4608} boundary cases, "
          f"{count - generic} BGPsec size profiles).")
    comparisons()
    if args.stress:
        print(f"Waves: sparse {args.stress}-node case passed (minimum width 2).")


if __name__ == "__main__":
    main()
