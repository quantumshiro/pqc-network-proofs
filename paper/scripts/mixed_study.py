#!/usr/bin/env python3
"""A second census, varying the required delay on each directed feed.

All orders are topological. For a fixed release assignment and batch
limit, compute exact optima by enumerating times. Ternary digit d in
position j requires separation d on edge j, where zero omits the edge.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from io import StringIO
from itertools import combinations, permutations, product
from math import comb, factorial

from bounds_study import PAPER, lean

CSV = PAPER / "data/mixed-delays.csv"
HEADER = ("sites", "capacity", "release_vectors", "numbered", "labeled",
          "grouped_tight", "interval_tight", "grouped_max_gap", "interval_max_gap")


def enumerate_times(n, edges, release):
    size = 3**len(edges)
    high = max(release) + 2*(n-1)
    cost = [[high+1]*n for _ in range(size)]
    for t in product(*(range(r, high+1) for r in release)):
        if min(x-r for x, r in zip(t, release)) > 0:
            continue  # Translation by one tick would improve this solution.
        code = sum(row*max(0, min(2, t[y]-t[x])) for x, y, row in edges)
        load = max(t.count(x) for x in t)
        cost[code][load-1] = min(cost[code][load-1], max(t))
    # A compatible ordering gives both positive choices to each forward
    # edge. The same downward summation therefore counts all linear extensions.
    ways = [0]*size
    for p in permutations(range(n)):
        ways[sum(2*row for x, y, row in edges if p[x] < p[y])] += 1
    for _, _, row in edges:
        for code in range(size-1, -1, -1):
            if code//row % 3 == 2:
                continue
            ways[code] += ways[code+row]
            for j in range(n):
                cost[code][j] = min(cost[code][j], cost[code+row][j])
    for opt in cost:
        for j in range(1, n):
            opt[j] = min(opt[j], opt[j-1])
        if max(opt) > high:
            raise ValueError("The canonical spaced order must fit")
    return cost, ways


def sweep(adj, k, release):
    bounds = list(release)
    for y, feed in enumerate(adj):
        counts = Counter((bounds[x], d) for x, d in feed)
        bounds[y] = max([bounds[y], max(0, len(feed)-1)//k] +
                        [a+d+(v-1)//k for (a, d), v in counts.items()])
    return bounds


def bounds(pred, reverse, release, k):
    n = len(pred)
    b = sweep(pred, k, release)
    g = sweep(reverse, k, [0]*n)[::-1]
    elementary = max([(n-1)//k] + [a+(v-1)//k for a, v in Counter(b).items()])
    tight = elementary
    for a in set(b):
        for d in set(g) | {0}:
            c = sum(x >= a and y >= d for x, y in zip(b, g))
            if c:
                tight = max(tight, a+d+(c-1)//k)
    return elementary, tight


def colored_dags(n):
    # Inclusion and exclusion over the possible sources. From a source
    # to each other vertex, the feed is absent, short or long.
    total = [1]
    for m in range(1, n+1):
        total.append(sum((-1)**(j+1)*comb(m, j)*3**(j*(m-j))*total[m-j] for j in range(1, m+1)))
    return total[n]


def census(n, replay):
    edges = [(x, y, 3**i) for i, (x, y) in enumerate(combinations(range(n), 2))]
    vectors = 2**n if n == 4 else 1
    totals = [[Counter() for _ in range(3)] for _ in range(n)]
    gaps = [[0]*2 for _ in range(n)]
    for mask in range(vectors):
        release = [(mask >> x) & 1 for x in range(n)]
        cost, ways = enumerate_times(n, edges, release)
        for code, (exact, multiplicity) in enumerate(zip(cost, ways)):
            pred, rev = [[] for _ in release], [[] for _ in release]
            for x, y, row in edges:
                d = code//row % 3
                if d:
                    pred[y].append((x, d))
                    rev[n-1-x].append((n-1-y, d))
            grouped, interval = zip(*(bounds(pred, rev, release, k) for k in range(1, n+1)))
            if replay is not None:
                v = next(replay, None)
                if v != [n, mask, code, *grouped, *interval]:
                    raise ValueError(f"Lean mismatch at {n=}, {mask=}, {code=}, {v=}")
            for j, (end, b, c) in enumerate(zip(exact, grouped, interval)):
                if not b <= c <= end:
                    raise ValueError(f"Invalid lower bound at {n=}, {mask=}, {code=}, k={j+1}")
                for freq, include in zip(totals[j], (True, end == b, end == c)):
                    if include:
                        freq[multiplicity] += 1
                gaps[j] = [max(gaps[j][0], end-b), max(gaps[j][1], end-c)]
    # The full family of release vectors is closed under relabeling.
    # Individual nonsymmetric vectors must not be weighted in isolation.
    for j, counts in enumerate(totals):
        values = [sum((Fraction(factorial(n)*v, d) for d, v in x.items()), Fraction(0))
                  for x in counts]
        if any(v.denominator != 1 for v in values) or values[0] != colored_dags(n)*vectors:
            raise ValueError("Inconsistent total after relabeling")
        yield [n, j+1, vectors, vectors*3**len(edges), *map(int, values), *gaps[j]]


def run(replay=None):
    checked = 0
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(HEADER)
    for n in [4, 5]:
        rows = list(census(n, replay))
        checked += sum(r[3] for r in rows)
        writer.writerows(rows)
        print(n, "sites, labeled, grouped tight, interval tight", [sum(r[i] for r in rows) for i in [4, 5, 6]],
              "largest gaps", [max(r[i] for r in rows) for i in [7, 8]])
    if replay is not None:
        if next(replay, None) is not None:
            raise ValueError("Unexpected extra output from Lean")
        print(f"Both bounds agree with Lean on {checked:,} numbered cases with variable delays.")
    return output.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="compare with the compiled Intervals module")
    parser.add_argument("--write", action="store_true", help="update the summary CSV")
    args = parser.parse_args()
    result = run((list(map(int, r.split(","))) for r in lean("MixedReplay").splitlines()) if args.lean else None)
    if args.write:
        CSV.write_text(result, encoding="utf-8")
    elif result != CSV.read_text(encoding="utf-8"):
        raise ValueError("Stale mixed-delays.csv. Inspect the result before running with --write.")
