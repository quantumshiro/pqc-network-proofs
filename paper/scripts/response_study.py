#!/usr/bin/env python3
"""Rebuild six protocol events and enumerate the joint tables at fixed marginals."""
from itertools import product

from check_rows import verify

HEAD = ("event", "v00", "v01", "v10", "v11", "x_pct", "y_pct",
        "minimum_pct", "product_pct", "maximum_pct")


def dns(overlap, low):
    # Owner points to the question. The signer name is uncompressed.
    key = lambda pk: 2 + 10 + 4 + pk
    sig = lambda size: 2 + 10 + 18 + 13 + size
    classical = 12 + 13 + 4 + 11 + 2*key(64) + sig(64)
    before = classical + 2*key(1312) + sig(2420)
    length = (before + key(1952) + sig(3309) if overlap else
              classical + 2*key(1952) + sig(3309))
    assert (classical, before, length) == (307, 5426, 10746 if overlap else 7595)
    return length <= 1232 or length <= min(65535, 8192 if low else 12288)


def auth(der, signature):
    # TLS handshake headers, zero request context, one certificate and
    # its empty extension vector, then the signature scheme and signature.
    return 4 + 1 + 3 + 3 + der + 2 + 4 + 2 + 2 + signature


def tls(server, client):
    schemes = ["SLH-DSA-SHAKE-128s", "SLH-DSA-SHA2-128s"]
    transmitted = auth(8201, 7856)
    assert transmitted == 16078
    return transmitted <= 16384 and schemes[server] in [schemes[client]]


def packed(length, floor):
    return sum(max(floor, 64 + min(1286, length-i)) for i in range(0, length, 1286))


def quic(two, small):
    # Include the extension header, client list length and key share headers.
    hello = 280 + 4 + 2 + 4 + 1184 + 32 + (4 + 1184 + 65 if two else 0)
    credit = 3*packed(hello, 1200)
    server = 98 + 4 + 4 + 1088 + 32
    payload = auth(4049, 2420) if small else auth(7536, 4627)
    flight = packed(server, 1200) + packed(312 + payload, 0)
    assert (hello, credit) == ((2759, 11700) if two else (1506, 7650))
    assert server == 1226 and flight == (8476 if small else 14426)
    return flight <= credit


def ike(bilateral, small):
    cap = 1280 - 40 - 8
    def cost(size):
        if size + 57 <= cap:
            return 1
        count = (size + cap - 62)//(cap-61)
        return count if bilateral and count <= 16 else None
    # INIT fits each way in the fixed profile. Both AUTH bodies are 256 bytes.
    req, rep = (800, 768) if small else (1184, 1088)
    parts = [1, 1, cost(req+8), cost(rep+8), cost(256), cost(256)]
    if None in parts:
        return False
    assert sum(parts) == (6 if small else 7)
    return True


def ssh(init, reply, reserve):
    field = lambda size: 4 + size
    label = field(len("ssh-mldsa44-ed25519"))
    host = field(label + field(32+1312))
    sig = field(label + field(64+2420))
    methods = [("mlkem", 1184, 1088), ("sntrup", 1158, 1039)]
    viable = []
    for name, key, ct in methods:
        tx = 1 + field(key+32)
        rx = 1 + host + field(ct+32) + sig
        assert (tx, rx) == ((1221, 5015) if name == "mlkem" else (1195, 4966))
        if tx <= (1221 if init else 1195) and rx <= (5015 if reply else 4966):
            viable.append(name)
    removals = [None, "classical", "mlkem", "sntrup"] if reserve else [None]
    return all(any(name != lost for name in viable) for lost in removals)


def counts(n, x, y):
    """Enumerate counts of all four cells by the number of 00 outcomes."""
    for neither in range(min(n-x, n-y)+1):
        only_y, only_x = n-x-neither, n-y-neither
        both = n-neither-only_y-only_x
        if both >= 0:
            yield neither, only_y, only_x, both


def passed(bits, weights):
    return sum(ok*w for ok, w in zip(bits, weights))


def check_binary():
    # All 16 tables, including degenerate marginals, in small populations.
    for n in range(1, 10):
        for x, y in product(range(n+1), repeat=2):
            cells = list(counts(n, x, y))
            assert [c[3] for c in cells] == list(range(max(0, x+y-n), min(x, y)+1))
            for bits in product((0, 1), repeat=4):
                a, b, c, d = bits
                for row in cells:
                    affine = a*n + (c-a)*x + (b-a)*y + (d-c-b+a)*row[3]
                    assert passed(bits, row) == affine


def study():
    check_binary()
    tests = (("DNSSEC", dns), ("TLS", tls), ("QUIC", quic), ("IKEv2", ike),
             ("SSH", lambda x, y: ssh(x, y, False)),
             ("SSH-reserve", lambda x, y: ssh(x, y, True)))
    for name, test in tests:
        bits = tuple(int(test(x, y)) for x, y in product((0, 1), repeat=2))
        results = [passed(bits, weights) for weights in counts(100, 80, 75)]
        # A product sample with 4/5 and 3/4 has 20 equally likely pairs.
        independent = 5*sum(test(i < 4, j < 3) for i, j in product(range(5), range(4)))
        assert len(results) == 21 and independent in results
        yield name, *bits, 80, 75, min(results), independent, max(results)


if __name__ == "__main__":
    verify(__doc__, "responses.csv", "ProtocolReplay", HEAD, study)
