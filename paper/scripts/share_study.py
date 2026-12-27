#!/usr/bin/env python3
"""Three signer-placement curves. Recompute them without a cut search."""
import argparse
from copy import deepcopy
import csv
import io
import json
from math import comb
from pathlib import Path
import subprocess

PAPER = Path(__file__).resolve().parents[1]
ROOT = PAPER.parent
N = 302
GOALS = (5000, 7500, 9000, 9500, 9900, 9990, 10000)


def cases():
    out = []
    for name, paths in (
        ("1か600の少なくとも一方", [[1, 2], [600, 2], [3, 4]]),
        ("1が必要", [[1, 2], [3, 4]]),
        ("1と600の両方", [[1, 600, 2], [3, 4]]),
    ):
        out.append(dict(name=name, population=list(range(1, 1001)),
                        installed=list(range(1, 899)) + [999, 1000],
                        signed=list(range(2, 600)), verified=[999, 1000],
                        policies=[[999, "pqOnly"], [1000, "pqOnly"], [1, "legacy"]],
                        losses=1, testAdditional=151, goalBasisPoints=9500,
                        demands=[dict(receiver=999, name="192.0.2.0/24", paths=paths),
                                 dict(receiver=1000, name="198.51.100.0/24", paths=[[5, 6], [7, 8]])]))
    return out


def decision(survey, added):
    """Only IDs appearing on paths can affect this test. Try every single loss."""
    active = set(survey["signed"]) | added
    relevant = {v for d in survey["demands"] for path in d["paths"] for v in path}
    return all(any(set(path) <= active - {lost} for path in d["paths"])
               for d in survey["demands"] for lost in (active & relevant) | {None})


def curves(inputs):
    for survey, expected in zip(inputs, ({1, 600}, {1}, {1, 600})):
        room = set(survey["installed"]) - set(survey["signed"])
        assert len(room) == N
        needed = {v for d in survey["demands"] for p in d["paths"] for v in p}
        assert room & needed == expected
    # Explicitly enumerate all choices of the two unconfirmed path IDs.
    flags = [[decision(s, chosen) for chosen in (set(), {1}, {600}, {1, 600})] for s in inputs]
    assert flags == [[False, True, True, True], [False, True, False, True], [False, False, False, True]]
    rows = []
    for m in range(N + 1):
        total = comb(N, m)
        ways = [comb(N-2, m-j) if j <= m else 0 for j in (0, 1, 1, 2)]
        counts = [sum(w for w, ok in zip(ways, successes) if ok) for successes in flags]
        assert sum(ways) == total
        assert counts[0] * N * (N-1) == total * (N * (N-1) - (N-m) * (N-m-1))
        assert counts[1] * N == total * m
        assert counts[2] * N * (N-1) == total * m * (m-1)
        rows.append((m, total, *counts))
    return rows


def thresholds(rows):
    values = {}
    for goal in GOALS:
        values[goal] = [next(r[0] for r in rows if r[2+i] * 10000 >= goal * r[1])
                        for i in range(3)]
    return values


def check_lean(inputs, rows, minima):
    request, expected = [], []
    for i, s in enumerate(inputs):
        for goal, results in minima.items():
            q = results[i]
            for m in (q - 1, q):
                z = deepcopy(s)
                z.update(testAdditional=m, goalBasisPoints=goal)
                request.append(z)
                expected.append((goal, q, m, rows[m][1], rows[m][2+i]))
    data = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                           "Tools/Adoption.lean", "json", "-"], cwd=ROOT, text=True,
                          check=True, input=json.dumps(request), stdout=subprocess.PIPE)
    answers = json.loads(data.stdout)
    assert len(answers) == len(expected)
    for answer, (goal, q, m, total, passed) in zip(answers, expected):
        assert answer["completions"] == dict(extra=m, total=str(total), passing=str(passed))
        assert answer["shareGoal"] == dict(basisPoints=goal, minimum=q, status="exact")
        assert (passed * 10000 >= goal * total) == (m == q)
    print(f"Lean agrees on both sides of {len(expected)//2} target thresholds for 1,000 ASes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    inputs = cases()
    rows = curves(inputs)
    minima = thresholds(rows)
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["extra", "total", "either", "one", "both"])
    writer.writerows(rows)
    for path, text in (
        (PAPER / "data/shares.csv", buf.getvalue()),
        (PAPER / "data/shares.json", "[\n" + ",\n".join(
            json.dumps(z, ensure_ascii=False, separators=(",", ":")) for z in inputs) + "\n]\n"),
    ):
        if args.write:
            path.write_text(text, encoding="utf-8")
        if path.read_bytes() != text.encode("utf-8"):
            raise SystemExit(f"Check {path.name} with share_study.py --write")
    print(f"{len(rows)*3} placement counts agree with the three closed forms.")
    for goal, counts in minima.items():
        print(f"{goal/100:g}%  {counts}")
    if args.lean:
        check_lean(inputs, rows, minima)


if __name__ == "__main__":
    main()
