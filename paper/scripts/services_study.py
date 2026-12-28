#!/usr/bin/env python3
"""Scale the number of active signers and demands. Percentages use integer rounding."""
from itertools import product

from check_rows import verify
from share_study import cases

HEAD = ("services", "signers", "demands", "lower_pct_1e6", "product_pct_1e6",
        "upper_pct_1e6", "product_reaches", "all_reach",
        "allowed_failures_999", "coverage_min_pct_1e6", "coverage_max_pct_1e6")


def rounded(a, b):
    q, rem = divmod(a * 10**8, b)
    return q + int(2*rem >= b)


def study():
    requests = cases()[2]["demands"]
    paths = [[set(p) for p in d["paths"]] for d in requests]
    active = {v for family in paths for path in family for v in path}
    pairs = [{2, 3}, {1, 4}, {600, 3}, {5, 7}, {6, 8}]
    failures = [set()] + [{a} for a in active] + pairs
    weights = [50000 - len(failures) + 1] + [1]*(len(failures)-1)

    def ok(z):
        return all(any(p.isdisjoint(z) for p in family) for family in paths)

    assert len(active) == 9 and len(requests) == 2
    assert all(ok(z) == (len(z) <= 1) for z in failures)
    assert all(any(ok(z) and z | {a} in pairs for z in failures) for a in active)
    total = sum(weights)
    good = sum(w for w, z in zip(weights, failures) if ok(z))
    assert total == 50000 and good == 49995
    # Independently enumerate all 15³ joint outcomes for three services.
    assert sum(a*b*c for (a, x), (b, y), (c, z) in product(zip(weights, failures), repeat=3)
               if ok(x) and ok(y) and ok(z)) == good**3
    for d in (1, 25, 26, 100, 500, 1000, 2000, 2500, 3000, 4000, 5000, 6000, 7000,
              7500, 8000, 9000, 10000, 15000, 20000, 25000, 50000, 100000, 111111):
        a, b = pow(good, d), pow(total, d)
        lo = max(0, total - d*(total-good))
        succeeds = 10000*a >= 9975*b
        robust = 10000*lo >= 9975*total
        assert succeeds == robust == (d <= 25)
        need = (999*d + 999)//1000
        # To have at least 'need' successes, at most d-need may fail.
        denominator = (d-need+1)*total
        minimum = max(0, denominator - d*(total-good))
        maximum = min(need*total, d*good)
        yield (d, d*len(active), d*len(paths), rounded(lo, total),
               rounded(a, b), rounded(good, total), int(succeeds), int(robust),
               d-need, rounded(minimum, denominator), rounded(maximum, need*total))


if __name__ == "__main__":
    verify(__doc__, "services.csv", "ServicesReplay", HEAD, study)
