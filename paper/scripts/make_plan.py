#!/usr/bin/env python3
"""Print one synthetic saved plan as JSON. No network or repository access."""
import argparse
import json
import sys


def example(kind, size=5):
    if kind == "line":
        # Each old sender requires one tick before the next site can switch.
        times = list(range(size))
        feeds = [(i, i+1, 1) for i in range(size-1)]
        capacity = min(2, size)
    elif kind == "forest":
        # q receivers each have q private senders. All share one change slot.
        q = size
        d = q*q
        times = list(range(d)) + [d+(i+1)*q-1 for i in range(q)]
        feeds = [(i, d+i//q, d) for i in range(d)]
        capacity = 1
    elif kind == "contention":
        # Distinct receiver groups still compete for the same early slots.
        times = [0, 2, 0, 1, 3]
        feeds = [(0, 1, 2), (2, 4, 2), (3, 4, 2)]
        capacity = 2
    else:
        raise ValueError(kind)
    last = max(times)
    return dict(format="pqc-network-proofs/1", profile="SLH-DSA-SHA2-128s", hops=8,
                extra=2000, extended=True, policy="sender-first", visibility="partial",
                capacity=capacity, sites=[
                    dict(id=i+1, earliest=0, latest=last, switchAt=t) for i, t in enumerate(times)
                ], feeds=[dict(source=x+1, receiver=y+1, delay=d) for x, y, d in feeds])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    p = parser.add_subparsers(dest="kind", required=True)
    p.add_parser("line", help="chain of N sites with unit delay").add_argument("size", type=int, metavar="N")
    p.add_parser("forest", help="Q receivers with Q private senders each").add_argument("size", type=int, metavar="Q")
    p.add_parser("contention", help="five-site example in the paper")
    args = parser.parse_args()
    size = getattr(args, "size", 5)
    if size < 1 or (args.kind == "forest" and size < 2):
        parser.error("N must be positive and Q must be at least 2")
    count = size*size + size if args.kind == "forest" else size
    if count >= 4294967295:
        parser.error("site IDs exceed the input range")
    json.dump(example(args.kind, size), sys.stdout, indent=2 if count < 25 else None)
    print()


if __name__ == "__main__":
    main()
