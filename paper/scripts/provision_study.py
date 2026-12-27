#!/usr/bin/env python3
"""Compare direct order enumeration with the Lean obstruction-set check.

A bit at position i in OK_z means that sender subset i works after each
loss of up to z paired senders, with an order chosen after the loss.
"""
import argparse
from collections import Counter
import csv
from io import StringIO
from itertools import permutations
import os
from pathlib import Path
import subprocess

PAPER = Path(__file__).resolve().parents[1]
V = tuple(range(4))
EDGES = tuple(permutations(V, 2))
GROUPS = [[i for i in range(16) if bin(i).count("1") == k] for k in range(5)]
COLS = ["mask", "feeds", "ok_0", "ok_1", "targeted_0", "arbitrary_0",
        "targeted_1", "arbitrary_1"]


def order_masks():
    # A sender prepared to supply both blocks can point to any receiver.
    # Each other feed must point forward in an order of the four sites.
    for order in permutations(V):
        ready = []
        for group in range(16):
            allowed = sum((1 << j) for j, (x, y) in enumerate(EDGES)
                          if (group >> x) & 1 or order.index(x) < order.index(y))
            ready.append(allowed)
        yield ready


ORDERS = list(order_masks())


def valid_after_loss(ok, i):
    return ok[i] and all(ok[i ^ (1 << x)] for x in V if (i >> x) & 1)


def counts(ok):
    targeted = next(k for k, g in enumerate(GROUPS) if any(ok[i] for i in g))
    arbitrary = next(k for k, g in enumerate(GROUPS) if all(ok[i] for i in g))
    return targeted, arbitrary


def outcomes(mask):
    ok = [any(mask & ~allowed[i] == 0 for allowed in ORDERS) for i in range(16)]
    one = [valid_after_loss(ok, i) for i in range(16)]
    values = [sum(1 << i for i in range(16) if flags[i]) for flags in (ok, one)]
    return [mask, bin(mask).count("1"), *values, *counts(ok), *counts(one)]


def replay(rows):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(PAPER / "build"), env.get("LEAN_PATH")]))
    data = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "paper/ProvisionReplay.lean"],
        cwd=PAPER.parent, env=env, text=True)
    checked = [list(map(int, x.split(","))) for x in data.splitlines()]
    if len(rows) != len(checked):
        raise ValueError("Wrong number of graphs")
    for row, actual in zip(rows, checked):
        if [row[0], row[2], row[3]] != actual:
            raise ValueError((row, actual))
    print(f"All {len(rows)*16*2:,} graph, sender set and loss budget combinations match Lean.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="compare the proved Lean decision (make proof first)")
    parser.add_argument("--write", action="store_true", help="replace provisioning.csv")
    args = parser.parse_args()
    rows = [outcomes(i) for i in range(4096)]
    stream = StringIO()
    csv.writer(stream, lineterminator="\n").writerows([COLS, *rows])
    path = PAPER / "data/provisioning.csv"
    if args.write:
        path.write_text(stream.getvalue(), encoding="utf-8")
    if path.read_text(encoding="utf-8") != stream.getvalue():
        raise ValueError(f"Stale file {path}")
    print(f"{len(rows)} graphs, {len(ORDERS)} serial orders, 16 possible sets of paired senders.")
    for i in (4, 5, 6, 7):
        dist = Counter(row[i] for row in rows)
        print(COLS[i], *(dist[k] for k in range(5)))
    for i in (4, 6):
        print("Targeting saves capacity on", sum(row[i] < row[i+1] for row in rows), "graphs")
    if args.lean:
        replay(rows)


if __name__ == "__main__":
    main()
