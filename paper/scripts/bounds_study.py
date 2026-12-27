#!/usr/bin/env python3
"""Test completion bounds against exact deadlines without sampling a graph.

Number vertices in topological order. Every numbered instance has n! label
assignments. Each labelled DAG occurs once for every topological order it
admits. Weight a numbered instance by n! / L with exact rational arithmetic.
No multiplicity is used for a statistical inference.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from io import StringIO
from itertools import combinations, permutations, product
from math import factorial
import os
from pathlib import Path
import subprocess

PAPER = Path(__file__).resolve().parents[1]
CSV = PAPER / "data/lower-bounds.csv"
HEADER = ("sites", "capacity", "numbered", "dags", "critical_tight",
          "capacity_tight", "grouped_tight", "gap_1", "gap_2plus", "max_gap",
          "interval_tight", "interval_max_gap")


def direct(n, edges):
    """Enumerate times first, then take subset minima for all subgraphs."""
    size = 1 << len(edges)
    sentinel = 2*n
    best = [[sentinel]*n for _ in range(size)]
    # For this uniform delay, spacing consecutive vertices by two ticks is
    # always sufficient in a topological order. Time translation lets us fix
    # the earliest change at zero, even if several sites switch together.
    for t in product(range(2*n-1), repeat=n):
        if 0 not in t:
            continue
        effective = sum(1 << i for i, (x, y) in enumerate(edges) if t[x]+2 <= t[y])
        width = max(t.count(x) for x in t)
        best[effective][width-1] = min(max(t), best[effective][width-1])
    # The number of valid orders is a separate sum over supersets.
    orders = [0]*size
    for p in permutations(range(n)):
        orders[sum(1 << i for i, (x, y) in enumerate(edges) if p[x] < p[y])] += 1
    for b in range(len(edges)):
        bit = 1 << b
        for m in range(size):
            if m & bit:
                continue
            orders[m] += orders[m | bit]
            for j in range(n):
                best[m][j] = min(best[m][j], best[m | bit][j])
    for row in best:
        for j in range(1, n):
            row[j] = min(row[j], row[j-1])
        if max(row) >= sentinel:
            raise ValueError("Missing topological schedule")
    return best, orders


def sweep(pred, k):
    """All nonzero lags in this study are two. Process a DAG once."""
    lo = []
    for incoming in pred:
        groups = Counter(lo[x] for x in incoming)
        lo.append(max([max(0, len(incoming)-1)//k] + [a+2+(c-1)//k for a, c in groups.items()]))
    return lo


def estimate(pred, reverse, k):
    """Count all threshold pairs directly, independently of Lean's scanner."""
    n = len(pred)
    lo = sweep(pred, k)
    hi = sweep(reverse, k)[::-1]
    grouped = max([(n-1)//k] + [a+(c-1)//k for a, c in Counter(lo).items()])
    # The smallest start and smallest tail within a qualifying group can
    # belong to different sites. Cross all pairs of observed thresholds.
    interval = grouped
    for a in set(lo):
        for d in set(hi) | {0}:
            count = sum(x >= a and y >= d for x, y in zip(lo, hi))
            if count:
                interval = max(interval, a+(count-1)//k+d)
    return grouped, interval


def census(n, replay=None):
    edges = list(combinations(range(n), 2))
    best, orders = direct(n, edges)
    # Keep integer subtotals by topological multiplicity. Convert only once
    # per distinct denominator so the final counts are exact and inexpensive.
    totals = [[Counter() for _ in range(7)] for _ in range(n)]
    worst = [0]*n
    improved_worst = [0]*n
    for mask, (opt, count) in enumerate(zip(best, orders)):
        pred = [[] for _ in range(n)]
        reverse = [[] for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                pred[y].append(x)
                reverse[n-1-x].append(n-1-y)
        longest = []
        for incoming in pred:
            longest.append(max([0] + [longest[x]+2 for x in incoming]))
        critical = max(longest)
        bounds, intervals = zip(*(estimate(pred, reverse, k) for k in range(1, n+1)))
        if replay is not None:
            row = next(replay, None)
            if row != [n, mask, *bounds, *intervals]:
                raise ValueError(f"Lean mismatch at {n=}, {mask=}: {row} vs {bounds}, {intervals}")
        for j, (last, lower) in enumerate(zip(opt, bounds)):
            simple = max(critical, (n-1)//(j+1))
            if not simple <= lower <= intervals[j] <= last:
                raise ValueError(f"Invalid bound at {n=}, {mask=}, k={j+1}")
            gap = last-lower
            for c, include in zip(totals[j], (True, critical == last, simple == last,
                                               gap == 0, gap == 1, gap >= 2, intervals[j] == last)):
                if include:
                    c[count] += 1
            worst[j] = max(worst[j], gap)
            improved_worst[j] = max(improved_worst[j], last-intervals[j])
    for k, row in enumerate(totals, 1):
        values = [sum((Fraction(factorial(n)*v, d) for d, v in c.items()), Fraction(0)) for c in row]
        if any(v.denominator != 1 for v in values) or sum(values[3:6]) != values[0]:
            raise ValueError(f"Non-integral multiplicity or incomplete count at {n=}, {k=}")
        yield [n, k, len(best), *map(int, values[:6]), worst[k-1], int(values[6]), improved_worst[k-1]]


def lean(driver="BoundReplay"):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(PAPER / "build")] + (
        [env["LEAN_PATH"]] if "LEAN_PATH" in env else []))
    return subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", f"paper/{driver}.lean"],
        cwd=PAPER.parent, env=env, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update the checked-in summary CSV")
    parser.add_argument("--lean", action="store_true", help="cross-check against the compiled Intervals module")
    args = parser.parse_args()
    replay = (list(map(int, r.split(","))) for r in lean().splitlines()) if args.lean else None
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(HEADER)
    # Inclusion-exclusion on the nonempty set of sources counts labelled DAGs
    # independently of the topological-order weighting above.
    from math import comb
    count = [1]
    for n in range(1, 7):
        count.append(sum((-1)**(j+1) * comb(n,j) * 2**(j*(n-j)) * count[n-j] for j in range(1,n+1)))
    checked = 0
    for n in (4, 5, 6):
        rows = list(census(n, replay))
        if not all(r[3] == count[n] for r in rows):
            raise ValueError("DAG count differs from inclusion-exclusion")
        writer.writerows(rows)
        checked += sum(r[2] for r in rows)
        print(f"{n} sites", [sum(r[i] for r in rows) for i in range(3,9)], "max gap", max(r[9] for r in rows),
              "interval tight", sum(r[10] for r in rows), "max gap", max(r[11] for r in rows))
    if replay is not None:
        if next(replay, None) is not None:
            raise ValueError("Unexpected extra output from Lean")
        print(f"All {checked:,} topologically numbered graph and capacity cases match Lean.")
    if args.write:
        CSV.write_text(output.getvalue(), encoding="utf-8")
    elif CSV.read_text(encoding="utf-8") != output.getvalue():
        raise ValueError("Stale lower-bounds.csv. Inspect the result before running with --write.")


if __name__ == "__main__":
    main()
