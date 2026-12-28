#!/usr/bin/env python3
"""Check service-wide probabilities with a single shared input and fixed pair laws."""
from fractions import Fraction
from itertools import product
from math import comb

from check_rows import verify
from response_study import study as responses
from services_study import rounded

HEAD = ("event", "checks", "x_pct_1e6", "p0_pct_1e6", "p1_pct_1e6",
        "single_pct_1e6", "separate_pct_1e6", "shared_pct_1e6",
        "lower_pct_1e6", "upper_pct_1e6")
SIZES = (1, 2, 10, 24, 25, 1000, 111111)


def routes():
    """Give each service nine private signer IDs and every primary path the same AS 0."""
    demands = (((1, 600, 2), (0, 3, 4)), ((5, 6), (7, 8)))
    nodes = {v for ps in demands for p in ps for v in p} - {0}
    pairs = [(2, 3), (1, 4), (600, 3), (5, 7), (6, 8)]
    weights = [([], 49986)] + [([i], 1) for i in nodes] + [(p, 1) for p in pairs]
    assert len(nodes) == 9 and sum(w for _, w in weights) == 50000

    def private(i, v):
        return (i, v) if v else (None, 0)

    def ok(up, states):
        lost = set() if up else {(None, 0)}
        lost.update(private(i, v) for i, stops in enumerate(states) for v in stops)
        return all(any(all(private(i, v) not in lost for v in p) for p in ps)
                   for i in range(len(states)) for ps in demands)

    rates = []
    for x in (0, 1):
        count = sum(w for stops, w in weights if ok(x, [stops]))
        for d in (2, 3):
            # Test the global path list directly with a single shared outage.
            joint = sum(a*b*c for (i, a), (j, b), (k, c) in product(weights, repeat=3)
                        if ok(x, [i, j, k][:d]))
            assert joint == count**d * 50000**(3-d)
        rates.append(count)
    assert rates == [49992, 49995]
    return ("BGPsec", 1, 99, *rates, 50000)


def check_endpoints():
    """All 16 binary tables. Enumerate dependence by placing each rare Y=0
    observation in one of four equally likely windows, within a fixed X.
    Every marginal has P(Y=1)=3/4. These schedules attain both bounds.
    """
    for d in range(1, 5):
        for a, b in product((0, 1), repeat=2):
            count = a + 3*b
            simultaneous = [sum(all((a, b)[j != k] for k in order) for j in range(4))
                            for order in product(range(4), repeat=d)]
            assert min(simultaneous) == max(0, 4 - d*(4-count))
            assert max(simultaneous) == count
            exact = sum(all((a, b)[y != 0] for y in outcomes)
                        for outcomes in product(range(4), repeat=d))
            assert exact == count**d
    for bits in product((0, 1), repeat=4):
        a, b, c, e = bits
        t, u = a + 3*b, c + 3*e
        for d in range(1, 5):
            # Count the choices of how many independent copies use each row.
            separate = sum(comb(d, k)*t**(d-k)*(4*u)**k for k in range(d+1))
            assert separate == (t+4*u)**d
            assert separate <= 5**(d-1)*(t**d + 4*u**d)


def study():
    check_endpoints()
    profiles = [routes()]
    for name, a, b, c, e, r, s, _, single, _ in responses():
        assert r == 80 and s == 75
        p0, p1 = a+3*b, c+3*e
        assert 5*(p0+4*p1) == single
        profiles.append((name, 1, 4, p0, p1, 4))
    for name, w0, w1, a, b, n in profiles:
        w = w0+w1
        num, den = w0*a+w1*b, w*n
        for d in SIZES:
            lo = w0*max(0, n-d*(n-a)) + w1*max(0, n-d*(n-b))
            # Work with common denominators. Even for 111,111 services
            # this needs no probability approximation or enumeration.
            shared = w0*a**d + w1*b**d
            base = w*n**d
            separate = num**d
            scale = den**d
            assert 0 <= lo*base <= shared*den <= num*base
            assert separate <= shared*w**(d-1)
            if name == "BGPsec":
                assert (shared*400 >= 399*base) == (lo*400 >= 399*den) == (d <= 24)
            if name == "DNSSEC":
                assert Fraction(shared, base) == Fraction(1, 5) + Fraction(4, 5 * 4**d)
            yield (name, d, rounded(w1, w), rounded(a, n), rounded(b, n),
                   rounded(num, den), rounded(separate, scale), rounded(shared, base),
                   rounded(lo, den), rounded(num, den))


if __name__ == "__main__":
    verify(__doc__, "shared.csv", "SharedReplay", HEAD, study)
