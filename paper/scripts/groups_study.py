#!/usr/bin/env python3
"""Compare the compact two-group checker with full small draws and hypergeometric weights."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb
import os
import random
import subprocess

from check_rows import PAPER

NAMES = ("G", "GH", "H")


def survives(a, additions):
    live = set(a["confirmed"]) | additions
    families = [[set(p) for p in demand] for demand in a["demands"]]
    # Enumerate all losses, including losses of newly added signers.
    for r in range(1+min(a["losses"], len(live))):
        for loss in combinations(live, r):
            active = live - set(loss)
            if not all(any(p <= active for p in family) for family in families):
                return False
    return True


def outcomes(pool, count, small):
    listed = pool["onPaths"]
    n, a = pool["size"], len(listed)
    if small:
        ids = listed + [-j-1 for j in range(n-a)]
        for s in combinations(ids, count):
            yield {v for v in s if v >= 0}, F(1, comb(n, count))
        return
    # Hypergeometric probability for the number i on paths, divided by
    # the number of ways to choose their identities within a.
    for i in range(a+1):
        ways = comb(count, i)*comb(n-count, a-i)
        if ways:
            for s in combinations(listed, i):
                yield set(s), F(ways, comb(n, a)*comb(a, i))


def answer(a, small):
    g, h = a["groupG"], a["groupH"]
    n, m = g["size"], h["size"]
    target = F(a["goalBasisPoints"], 10000)
    memo = {}

    def value(k, l):
        if (k, l) not in memo:
            terms = [(survives(a, x | y), p*q)
                     for (x, p), (y, q) in product(outcomes(g, k, small), outcomes(h, l, small))]
            assert sum(p for _, p in terms) == 1
            memo[k, l] = sum((p for ok, p in terms if ok), F(0))
        return memo[k, l]

    def at(t, plan):
        # Check the alternating schedule by consuming the shorter side
        # completely before assigning the tail to the remaining side.
        if plan == "G":
            k = min(t, n)
        elif plan == "H":
            k = max(0, t-m)
        elif t <= 2*min(n, m):
            k = t - t//2
        else:
            k = n if n < m else t-m
        return value(k, t-k)

    def minimum(plan):
        if small:
            options = [at(t, plan) for t in range(n+m+1)]
            assert options == sorted(options)
            return next((str(t) for t, r in enumerate(options) if r >= target), None)
        if at(n+m, plan) < target:
            return None
        # Greedily construct the last failing stage, one binary digit at a time.
        before = -1
        for bit in reversed(range((n+m).bit_length())):
            candidate = before + (1 << bit)
            if candidate <= n+m and at(candidate, plan) < target:
                before = candidate
        assert before == -1 or at(before, plan) < target
        assert at(before+1, plan) >= target
        return str(before+1)

    r = value(g["take"], h["take"])
    return dict(name=a["name"], numerator=str(r.numerator), denominator=str(r.denominator),
                patterns=str(2**(len(g["onPaths"])+len(h["onPaths"]))),
                goalBasisPoints=a["goalBasisPoints"], reached=r >= target,
                minimum={p: minimum(p) for p in NAMES})


def small_cases():
    randomizer = random.Random(20261228)
    for n, h, losses, ix in product(range(4), range(4), range(3), range(3)):
        a, b = randomizer.randrange(n+1), randomizer.randrange(h+1)
        g_ids, h_ids = list(range(10, 10+a)), list(range(20, 20+b))
        ids = [1, 2, 3] + g_ids + h_ids + [90]
        demands = [[[i] for i in ids], []]
        for _ in range(ix+losses):
            demands[1].append(randomizer.sample(ids, randomizer.randint(1, 3)))
        if ix == 2:
            demands[1].extend([[1], [2, 3]])
            demands.append([[v, 3] for v in g_ids+h_ids] or [[3]])
        yield dict(name=f"small-{n}-{h}-{losses}-{ix}",
                   groupG=dict(size=n, take=randomizer.randint(0, n), onPaths=g_ids),
                   groupH=dict(size=h, take=randomizer.randint(0, h), onPaths=h_ids),
                   confirmed=[1, 2, 3], unavailable=[90], losses=losses,
                   demands=demands, goalBasisPoints=randomizer.choice((0, 2500, 5000, 9500, 10000)))


def lean(doc, error=None):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(PAPER / "build"), env.get("LEAN_PATH")]))
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             "paper/CheckGroups.lean", "-"], text=True, cwd=PAPER.parent, env=env,
                            input=json.dumps(doc), capture_output=True)
    if error:
        assert result.returncode == 2 and error in result.stderr and not result.stdout, result
        return
    if result.returncode:
        raise SystemExit(result.stderr + result.stdout or f"CheckGroups exited {result.returncode}")
    return json.loads(result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate groups-results.json")
    parser.add_argument("--lean", action="store_true", help="run the Lean checker")
    args = parser.parse_args()
    samples = json.loads((PAPER / "data/groups.json").read_text(encoding="utf-8"))
    expected = [answer(a, False) for a in samples]
    path = PAPER / "data/groups-results.json"
    encoded = (json.dumps(expected, indent=2, ensure_ascii=False) + "\n").encode()
    if args.write:
        path.write_bytes(encoded)
    if path.read_bytes() != encoded:
        raise SystemExit("Stale groups-results.json. Run groups_study.py --write")
    small = list(small_cases())
    truth = [answer(a, True) for a in small]
    assert truth == [answer(a, False) for a in small]
    print(f"Verified {len(small)} small exhaustive cases and {len(samples)} compact inputs.")
    if args.lean:
        actual = lean(samples + small)
        assert len(actual) == len(samples) + len(small)
        for row, target in zip(actual, expected + truth):
            assert row == target, (row, target)
        for key, value, fragment in (
            ("goalBasisPoints", 10001, "goalBasisPoints"),
            ("confirmed", [1, 2, 3, 4, 5, 6, 7, 8], "overlapping"),
            ("unavailable", [90000], "Classify"),
            ("groupG", dict(size=1, take=2, onPaths=[1]), "take exceeds"),
            ("patternBudget", 3, "patterns exceed"),
            ("groupD", {}, "Unexpected field"),
            ("demands", [[[]]], "required signers"),
        ):
            bad = deepcopy(samples[0])
            bad[key] = value
            lean([samples[0], bad], fragment)
        print("Lean matches all three searches and all rational probabilities. Seven invalid inputs rejected.")


if __name__ == "__main__":
    main()
