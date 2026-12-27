#!/usr/bin/env python3
"""Exhaustive four-site comparison. No traffic or graph sampling.

Bit i of mask selects the i-th lexicographic (source, receiver) pair in
permutations(range(4), 2). Both directions may be present. Feed signatures
and keys are assumed ready. No observed routes are used.
"""
import argparse
from collections import Counter
import csv
from io import StringIO
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import tempfile

PAPER = Path(__file__).resolve().parents[1]
V = list(range(4))
EDGES = list(permutations(V, 2))
SCENARIOS = ("paired", "sender-first")
FIELDS = ["mask", "feeds", "paired_width", "paired_partial", "sender_first_width", "sender_first_partial"]


def schedules():
    # Every weak ordering has a unique encoding by consecutive indices
    # starting at zero. Idle ticks make no difference in the static model.
    for times in product(V, repeat=len(V)):
        if set(times) != set(range(1 + max(times))):
            continue
        width = max(Counter(times).values())
        atomic = set()
        partial = set()
        for tick in range(1 + max(times)):
            prev = sum(1 << x for x in V if times[x] < tick)
            batch = sum(1 << x for x in V if times[x] == tick)
            atomic.update([prev, prev | batch])
            partial.update(prev | part for part in range(16) if part & ~batch == 0)
        yield width, atomic, partial


ORDERS = list(schedules())


def oracle(feeds, mode):
    # Evaluate endpoint states directly. No path search or SCC routine.
    def works(mask, x, y):
        src, dst = (mask >> x) & 1, (mask >> y) & 1
        return src == dst or (mode == "sender-first" and src == 1 and dst == 0)
    allowed = {s for s in range(16) if all(works(s, x, y) for x, y in feeds)}
    width = min(k for k, a, _ in ORDERS if a <= allowed)
    partial = any(p <= allowed for _, _, p in ORDERS)
    return width, int(partial)


def compare():
    for mask in range(1 << len(EDGES)):
        feeds = [edge for i, edge in enumerate(EDGES) if mask & (1 << i)]
        a = oracle(feeds, "paired")
        b = oracle(feeds, "sender-first")
        yield [mask, len(feeds), *a, *b]


def replay_lean(rows):
    cases = []
    expected = []
    for mask, _, a, ap, b, bp in rows:
        # Use documentation ASNs in the BGPsec input (AS 0 is invalid).
        edges = [(64496+x, 64496+y) for i, (x, y) in enumerate(EDGES) if mask & (1 << i)]
        for mode, width, partial in zip(SCENARIOS, (a, b), (ap, bp)):
            # The paired policy is compiled from actual length inputs.
            # The other Boolean table follows Policy.delivery_eq and the
            # same two successful endpoint tests.
            feeds = [dict(source=x, receiver=y, hops=8, suite="SLH-DSA-SHA2-128s",
                          extra=2000, extended=True, dual=True) for x, y in edges]
            checks = [dict(left=x, right=y, before=True, leftOnly=True,
                           rightOnly=False, after=True) for x, y in edges]
            paired = mode == "paired"
            cases.append(dict(name=f"{mask}-{mode}", nodes=[64496+i for i in V], targets=[], frozen=[],
                              maxBatch=4, maxEarly=4, checks=[] if paired else checks,
                              feeds=feeds if paired else []))
            expected.append((width, bool(partial)))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "graphs.json"
        path.write_text(json.dumps(cases, separators=(",", ":")), encoding="utf-8")
        reports = json.loads(subprocess.check_output(
            ["lake", "env", "lean", "--run", "Tools/Waves.lean", "--json", str(path)],
            cwd=PAPER.parent))
    if len(reports) != len(cases):
        raise ValueError("Unexpected Lean report count")
    for case, result, want in zip(cases, reports, expected):
        p = result["plan"]
        if case["name"] != result["name"] or not p or not p["possible"]:
            raise ValueError(case["name"])
        if (p["width"], p["interleaved"]) != want:
            raise ValueError((case["name"], p, want))
    print(f"Lean CLI agrees with exhaustive scheduling on {len(reports)} policy/graph pairs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also compare every graph to the Lean CLI")
    parser.add_argument("--write", action="store_true", help="regenerate the per-graph CSV")
    args = parser.parse_args()
    rows = list(compare())
    stream = StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerows([FIELDS, *rows])
    path = PAPER / "data/rollouts.csv"
    if args.write:
        path.parent.mkdir(exist_ok=True)
        path.write_text(stream.getvalue(), encoding="utf-8")
    if path.read_text(encoding="utf-8") != stream.getvalue():
        raise ValueError(f"Stale file {path}")
    outcome = [[sum(row[j] == k for row in rows) for k in (1, 2, 3, 4)]
               + [sum(row[j+1] for row in rows)] for j in (2, 4)]
    improved = sum(r[2] > r[4] for r in rows)
    if len(ORDERS) != 75 or improved != 2396 or any(r[2] < r[4] for r in rows):
        raise ValueError("Unexpected order inventory or direction of change")
    if outcome != [[1, 45, 216, 3834, 1], [543, 867, 1080, 1606, 543]]:
        raise ValueError(outcome)
    print(f"{len(rows)} graphs, {len(ORDERS)} orders per policy, {improved} smaller atomic widths.")
    for name, counts in zip(SCENARIOS, outcome):
        print(name, *counts)
    if args.lean:
        replay_lean(rows)


if __name__ == "__main__":
    main()
