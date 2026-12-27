#!/usr/bin/env python3
"""Exhaustive deadline checks for the paper. All site IDs here are synthetic.

A four-site mask uses the same bit order as policy_study.py. In the CSV an
empty cell means no uninterrupted rollout exists. All acyclic graphs admit
a serial order spaced by two ticks, so indices 0 through 6 suffice.
"""
import argparse
import csv
from collections import Counter
from io import StringIO
from itertools import permutations, product
import os
from pathlib import Path
import subprocess

PAPER = Path(__file__).resolve().parents[1]
BUILD = PAPER / "build"
EDGES = list(permutations(range(4), 2))
WINDOWS = [(0, 0), (0, 2), (1, 1), (1, 2), (2, 2), (2, 1)]
RESULTS = PAPER / "data/deadlines.csv"


def assignments():
    # Direct enumeration of all 7^4 time assignments. A schedule works on
    # every subgraph of the set of feeds on which it passes all sends.
    best = [[7] * 4 for _ in range(4096)]
    for times in product(range(7), repeat=4):
        k = max(Counter(times).values())
        h = max(times)
        # Every send succeeds iff each sender's last old packet arrives by
        # the receiver's switch index. Here D=2 exceeds the one-tick gap.
        allowed = sum(1 << i for i, (x, y) in enumerate(EDGES) if times[x]+2 <= times[y])
        mask = allowed
        while True:
            for col in range(k-1, 4):
                best[mask][col] = min(best[mask][col], h)
            if not mask:
                break
            mask = (mask-1) & allowed
    return best


def direct(a, b, x, y, m, dmax, capacity, expose):
    # Enumerate visible subsets and all sends through the first tick at
    # which both endpoints have switched. All later sends use cell 11 too.
    def cell(left, right):
        return bool(m & (1 << (int(left) + 2*int(right))))

    for times in product(range(a[0], a[1]+1), range(b[0], b[1]+1)):
        if max(Counter(times).values()) > capacity:
            continue
        if expose and any(
            not cell((times[x], x) in changed, (times[y], y) in changed)
            for tick in set(times) for subset in range(4)
            for changed in [{(t, i) for i, t in enumerate(times)
                             if t < tick or (t == tick and subset & (1 << i))}]
        ):
            continue
        if all(cell(times[x] < send, times[y] < send + delay)
               for send in range(max(times) + 2) for delay in range(dmax+1)):
            return True
    return False


def tiny_oracle():
    for x, y, m in product(range(2), range(2), range(16)):
        yield "".join("1" if direct(a, b, x, y, m, d, k, partial) else "0"
                      for a, b, d, k, partial in product(
                          WINDOWS, WINDOWS, range(3), range(3), (False, True)))


def compile_lean():
    BUILD.mkdir(exist_ok=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--root=paper",
                    "-o", "paper/build/Windows.olean", "paper/Windows.lean"],
                   cwd=PAPER.parent, check=True)


def lean(*arguments):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(BUILD)] + (
        [env["LEAN_PATH"]] if "LEAN_PATH" in env else []))
    return subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "paper/WindowReplay.lean",
         *arguments], cwd=PAPER.parent, env=env, text=True)


def cross_check(rows, compiled):
    if not compiled:
        compile_lean()
    outputs = lean("4096").splitlines()
    if len(outputs) != 4096:
        raise ValueError("Unexpected number of Lean results")
    orders = 0
    for i, line in enumerate(outputs):
        mask, *data, certificates = map(int, line.split(","))
        if mask != i or data != rows[i]:
            raise ValueError(f"Mismatch at mask {i} ({line}) vs {rows[i]}")
        orders += certificates
    if orders != 2849:
        raise ValueError("Unexpected compatible order count")
    print(f"16,384 four-site deadlines agree with Lean ({orders:,} compatible orders).")
    tiny = list(tiny_oracle())
    computed = lean("--small").splitlines()
    if len(tiny) != len(computed):
        raise ValueError("Unexpected number of two-site result groups")
    for i, (a, b) in enumerate(zip(tiny, computed)):
        if a != b:
            raise ValueError(f"Two-site mismatch in group {i}")
    print(f"{sum(map(len, tiny)):,} two-site feasibility decisions agree with Lean.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the CSV")
    parser.add_argument("--lean", action="store_true", help="compare against both Lean procedures")
    parser.add_argument("--compiled", action="store_true", help="use Windows.olean built by make proof")
    args = parser.parse_args()
    rows = assignments()
    stream = StringIO()
    out = csv.writer(stream, lineterminator="\n")
    out.writerow(["mask", "feeds", "last_k1", "last_k2", "last_k3", "last_k4"])
    for mask, row in enumerate(rows):
        out.writerow([mask, bin(mask).count("1"), *("" if n == 7 else n for n in row)])
    if args.write:
        RESULTS.parent.mkdir(exist_ok=True)
        RESULTS.write_text(stream.getvalue(), encoding="utf-8")
    if stream.getvalue() != RESULTS.read_text(encoding="utf-8"):
        raise ValueError("Stale data/deadlines.csv")
    for k in range(4):
        counts = Counter(row[k] for row in rows)
        print(f"k={k+1}   H=0..6", *[counts[i] for i in range(7)], "infeasible", counts[7])
    with (PAPER / "data/rollouts.csv").open(encoding="utf-8") as f:
        structural = list(csv.DictReader(f))
    if len(structural) != 4096 or any((row[0] < 7) != bool(int(ref["sender_first_partial"]))
                                      or mask != int(ref["mask"])
                                      for mask, (ref, row) in enumerate(zip(structural, rows))):
        raise ValueError("Cyclic cases differ from the static experiment")
    stars = {sum(1 << i for i, edge in enumerate(EDGES) if edge[role] == v)
             for v, role in product(range(4), (0, 1))}
    if {mask for mask, row in enumerate(rows) if row[1] != row[2]} != stars:
        raise ValueError("Unexpected non-star case")
    if args.lean:
        cross_check(rows, args.compiled)


if __name__ == "__main__":
    main()
