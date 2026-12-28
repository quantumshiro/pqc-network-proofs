#!/usr/bin/env python3
"""Exact enumeration of rollout and outage, with witnesses for both sharp bounds."""
import argparse
import csv
from fractions import Fraction as F
import io
from itertools import permutations
import json
import os
from pathlib import Path
import subprocess

PAPER = Path(__file__).resolve().parents[1]
ROOT = PAPER.parent
FILE = PAPER / "data/probability.csv"
HEAD = ("order", "outage", "extra", "passing_weight", "order_weight",
        "available_weight", "joint_weight", "lower_weight", "upper_weight")
GOAL = F(9975, 10000)


def witness(rows, cols, u):
    """Split the event table, preserving each individual order and outage mass.

    rows: (order probability, survives any one loss, actual outcomes by outage)
    cols: (outage probability, only AS 4 down)
    """
    r = sum(p for p, passed, _ in rows if passed)
    h = sum(p for p, only in cols if only)
    table = ((1 - r - h + u, h - u), (r - u, u))
    row_sums = [F(0)] * len(rows)
    col_sums = [F(0)] * len(cols)
    available = F(0)
    joint = {}
    for i, (p, passed, outcomes) in enumerate(rows):
        for j, (q, only) in enumerate(cols):
            cell = table[passed][only]
            denom = (r if passed else 1 - r) * (h if only else 1 - h)
            if not denom:
                assert cell == 0
                continue
            mass = F(cell) * p * q / denom
            assert mass >= 0
            joint[i, j] = mass
            row_sums[i] += mass
            col_sums[j] += mass
            if outcomes[j]:
                available += mass
    assert row_sums == [p for p, _, _ in rows]
    assert col_sums == [p for p, _ in cols]
    return available, joint


def study():
    survey = json.loads((ROOT / "examples/known-signers.json").read_text(encoding="utf-8"))[0]
    base = set(survey["signed"])
    room = sorted(set(survey["installed"]) - base)
    assert base == {1, 4} and room == [2, 3, 5, 6] and survey["losses"] == 1
    assert survey["verified"] == [6] and survey["policies"] == [[6, "pqOnly"]]
    assert {d["receiver"] for d in survey["demands"]} == {6}
    demands = [[set(p) for p in d["paths"]] for d in survey["demands"]]

    def live(active):
        return all(any(path <= active for path in demand) for demand in demands)

    orders = list(permutations(room))
    assert len(orders) == len(set(orders)) == 24
    losses = [set(), {1}, {4}, {1, 4}]
    for order, weights in (("uniform", [1, 1, 1, 1]), ("weighted", [9, 7, 2, 2])):
        first = dict(zip(room, weights))
        n = sum(first[o[0]] for o in orders)
        for outage, both in (("independent", 1), ("shared", 100)):
            counts = [9800 + both, 100 - both, 100 - both, both]
            cols = [(F(c, 10000), z == {4}) for c, z in zip(counts, losses)]
            assert sum(counts) == 10000
            assert all(sum(c for c, z in zip(counts, losses) if a in z) == 100 for a in base)
            p, q = F(1, 100), F(both, 10000)
            h = p - q
            values = []
            stages = []
            extrema = {}
            for m in range(5):
                passed = good = 0
                rows = []
                for o in orders:
                    active = base.union(o[:m])
                    w = first[o[0]]
                    robust = live(active) and all(live(active - {i}) for i in active)
                    outcomes = [live(active - z) for z in losses]
                    rows.append((F(w, n), robust, outcomes))
                    passed += w * robust
                    good += w * sum(c for c, ok in zip(counts, outcomes) if ok)
                total = n * 10000
                r, a = F(passed, n), F(good, total)
                assert a == F(99, 100) + r * h
                lo, hi = max(F(0), r + h - 1), min(r, h)
                (low, worst), (high, best) = (witness(rows, cols, u) for u in (lo, hi))
                stages.append([outcomes for _, _, outcomes in rows])
                if m == 2:
                    extrema[2] = worst
                if m == 1:
                    extrema[3] = best
                assert low == F(99, 100) + lo <= a <= high == F(99, 100) + hi
                assert (low * total).denominator == (high * total).denominator == 1
                assert 1 - p <= low <= a <= high <= 1 - q
                if r == 1:
                    assert low == high == 1 - q
                # Invert both target inequalities, including boundary equality.
                for g in {F(0), 1 - p, 1 - q, GOAL, F(1), low, high, a}:
                    if g <= 1 - p:
                        assert low >= g
                    elif g > 1 - q:
                        assert high < g
                    else:
                        assert (a >= g) == (r >= (g + p - 1) / h)
                        assert (low >= g) == (r >= g + q)
                values.append((r, a, low, high))
                yield (order, outage, m, passed, n, good, total, int(low * total), int(high * total))
            # One witness per curve, fixed across all five prefix lengths.
            for column, joint in extrema.items():
                for ok, result in zip(stages, values):
                    actual = sum(a for (i, j), a in joint.items() if ok[i][j])
                    assert actual == result[column]
            if outage == "independent":
                assert (GOAL + p - 1) / h == F(25, 33)
                assert GOAL + q == F(9976, 10000)
            assert all(list(xs) == sorted(xs) for xs in zip(*values))
            target = 2 if order == "uniform" else 1
            for m, (_, a, low, high) in enumerate(values):
                if outage == "independent":
                    assert (a >= GOAL) == (m >= target)
                    assert (low >= GOAL) == (m >= 3)
                    assert (high >= GOAL) == (m >= 1)
                else:
                    assert high == low == a == F(99, 100) < GOAL


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate data/probability.csv")
    parser.add_argument("--lean", action="store_true", help="compare with the compiled Lean example")
    args = parser.parse_args()
    rows = list(study())
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(HEAD)
    writer.writerows(rows)
    if args.write:
        FILE.write_bytes(out.getvalue().encode())
    if FILE.read_bytes() != out.getvalue().encode():
        raise SystemExit("Stale probability.csv. Run probability_study.py --write")
    print(f"{len(rows)} exact rollout/outage cases and {2 * len(rows)} extremal couplings verified.")
    print("Each of eight full endpoint curves uses one common coupling at all five stages.")
    if args.lean:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(PAPER / "build"), env.get("LEAN_PATH")]))
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "paper/ProbabilityReplay.lean"],
                                cwd=ROOT, env=env, text=True, check=True, stdout=subprocess.PIPE)
        if list(csv.reader(io.StringIO(result.stdout))) != [list(map(str, r[:7])) for r in rows]:
            raise SystemExit("The Lean and Python enumerations disagree")
        print("Lean agrees on the order and product weights in every row.")


if __name__ == "__main__":
    main()
