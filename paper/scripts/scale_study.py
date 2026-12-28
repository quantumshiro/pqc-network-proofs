#!/usr/bin/env python3
"""Check all four dependence assumptions for the large signer survey."""
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from math import comb

from check_rows import PAPER, verify
from share_study import cases, decision

HEAD = ("population", "confirmed", "group_size", "group_law", "outage_coupling",
        "requirement", "plan", "minimum", "k", "l", "before_num", "at_num", "den")
MARKS = (set(), {600}, {1}, {1, 600})
OUTAGES = (set(), {2}, {3}, {2, 3})
TARGET = Fraction(9975, 10000)


def actual(survey, extra, outage):
    active = (set(survey["signed"]) | extra) - outage
    return all(any(set(path) <= active for path in d["paths"]) for d in survey["demands"])


def pair_weights(n, k, l, group):
    # Two independent uniform ranks have n² possible pairs. With a single
    # uniform rank, compare its copy and its reflection in the second group.
    if group == "product":
        return [((n-k)*(n-l), (n-k)*l, k*(n-l), k*l)]
    return [(n-k-l+u, l-u, k-u, u) for u in (min(k, l), max(0, k+l-n))]


def retained(flags, n, k, l, group):
    return min(sum(flag*w for flag, w in zip(flags, row)) for row in pair_weights(n, k, l, group))


def check_small(survey, flags):
    # Actually choose every subset. Then allow all bijections of the
    # marked ranks, holding the same bijection across all stages.
    for n in range(1, 6):
        group_g = [1] + list(range(20, 20+n-1))
        group_h = [600] + list(range(30, 30+n-1))
        for m in range(2*n+1):
            splits = []
            for k in range(max(0, m-n), min(m, n)+1):
                l = m-k
                trials = [decision(survey, set(g+h)) for g, h in
                          product(combinations(group_g, k), combinations(group_h, l))]
                indep = retained(flags, n, k, l, "product")
                assert Fraction(sum(trials), len(trials)) == Fraction(indep, n*n)
                joints = [sum(flags[2*(i < k) + (j < l)] for i, j in enumerate(perm))
                          for perm in permutations(range(n))]
                worst = retained(flags, n, k, l, "all")
                assert worst == min(joints)
                assert max(joints) == max(sum(ok*w for ok, w in zip(flags, row))
                                          for row in pair_weights(n, k, l, "all"))
                splits.append((indep, worst))
            for vals in zip(*splits):
                if all(flags[1:]):
                    assert vals[0] == vals[-1] == max(vals) and vals[len(vals)//2] == min(vals)
                elif flags[2]:
                    assert vals[0] == min(vals) and vals[-1] == max(vals)
                else:
                    assert vals[0] == vals[-1] == min(vals) and vals[len(vals)//2] == max(vals)
            if not flags[2]:
                assert len({w for _, w in splits}) == 1


def check_survey(survey, flags):
    room = set(survey["installed"]) - set(survey["signed"])
    g = {1} | set(range(601, 751))
    h = {600, 999, 1000} | set(range(751, 899))
    assert g.isdisjoint(h) and g | h == room and len(g) == len(h) == 151
    # Recover the earlier unstratified placement counts by mixing quota
    # splits with their actual multiplicities. Includes 0 and 302 additions.
    for m in range(303):
        passed = 0
        for k in range(max(0, m-151), min(m, 151)+1):
            l = m-k
            a = [comb(150, k), comb(150, k-1) if k else 0]
            b = [comb(150, l), comb(150, l-1) if l else 0]
            weights = [x*y for x in a for y in b]
            number = sum(w*ok for w, ok in zip(weights, flags))
            assert number*151**2 == sum(weights)*retained(flags, 151, k, l, "product")
            passed += number
        assert passed == sum(comb(300, m-len(z)) for ok, z in zip(flags, MARKS)
                             if ok and m >= len(z))


def stage(n, m, plan):
    if plan == "G":
        return min(m, n), max(m-n, 0)
    if plan == "H":
        return max(m-n, 0), min(m, n)
    return m-m//2, m//2


def probability(flags, n, m, group, outage, plan):
    k, l = stage(n, m, plan)
    count = retained(flags, n, k, l, group)
    den = n*n if group == "product" else n
    # Only loss of AS 3 alone distinguishes ready from unready states.
    # Pair those losses with unready states first for the universal test.
    rescued = (99*count if outage == "product" else max(0, 99*den - 10000*(den-count)))
    return Fraction(9900*den + rescued, 10000*den), count, den


def study():
    inputs = json.loads((PAPER / "data/shares.json").read_text(encoding="utf-8"))
    assert inputs == cases()
    tests = []
    for survey in inputs:
        flags = [decision(survey, subset) for subset in MARKS]
        for z, ok in zip(MARKS, flags):
            assert [actual(survey, z, loss) for loss in OUTAGES] == [True, True, ok, False]
        check_small(survey, flags)
        check_survey(survey, flags)
        tests.append(flags)

    for factor, group, outage in product([1, 1000], ["product", "all"], ["product", "all"]):
        n = 151*factor
        for name, flags in zip(("either", "first", "both"), tests):
            for plan in ("G", "GH", "H"):
                def at(m):
                    return probability(flags, n, m, group, outage, plan)
                lo, hi = 0, 2*n
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if at(mid)[0] >= TARGET:
                        hi = mid
                    else:
                        lo = mid
                a, before, den = at(lo)
                b, now, other = at(hi)
                assert a < TARGET <= b and den == other
                yield (1000*factor, 598*factor, n, group, outage, name, plan, hi,
                       *stage(n, hi, plan), before, now, den)


if __name__ == "__main__":
    verify(__doc__, "scale.csv", "ScaleReplay", HEAD, study)
