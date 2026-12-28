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


def acyclic(edges, keep):
    """Remove sinks from the induced digraph. A nonempty remainder has a cycle."""
    while keep:
        tails = 0
        for x, y in edges:
            if keep & (1 << y):
                tails |= 1 << x
        if keep & tails == keep:
            return False
        keep &= tails
    return True


def compare_orders(rows):
    """Check the directed deletion test and the two choices of quantifier order."""
    all_sites = (1 << len(V)) - 1
    groups = range(all_sites + 1)
    single_faults = [1 << x for x in V]
    fixed = adaptive = 0
    for mask, _, ok_0, ok_1, *_ in rows:
        edges = [e for j, e in enumerate(EDGES) if mask & (1 << j)]
        dag = [acyclic(edges, keep) for keep in groups]
        # Each row holds the order fixed and varies the surviving senders.
        orders = [[mask & ~allowed[b] == 0 for b in groups] for allowed in ORDERS]
        for b in groups:
            # Keep V minus (B minus F). F ranges over all vertices, even outside B.
            keep = all_sites ^ b
            after = dag[keep] and all(dag[keep | f] for f in single_faults)
            if dag[keep] != bool(ok_0 & (1 << b)) or after != bool(ok_1 & (1 << b)):
                raise ValueError(f"Deletion and adaptive order disagree at {mask=}, {b=}")
            common = any(valid_after_loss(order, b) for order in orders)
            if common != dag[all_sites] or (common and not after):
                raise ValueError(f"Fixed order and full graph disagree at {mask=}, {b=}")
            fixed += common
            adaptive += after
    total = len(rows) * len(groups)
    print(f"Directed deletion agrees on {2*total:,} cases across both fault budgets.")
    print(f"One fault, {total:,} placements: {fixed:,} fixed, "
          f"{adaptive-fixed:,} adaptive only, {total-adaptive:,} infeasible.")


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
    compare_orders(rows)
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
