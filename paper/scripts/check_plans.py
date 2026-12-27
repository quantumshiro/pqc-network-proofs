#!/usr/bin/env python3
"""Regression checks for the saved-plan reader. Run after make proof."""
from copy import deepcopy
import csv
import json
import os
from pathlib import Path
import subprocess
import tempfile

from make_plan import example

PAPER = Path(__file__).resolve().parents[1]
BUILD = PAPER / "build"


def run_plan(path, expected=0):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(BUILD)] + (
        [env["LEAN_PATH"]] if "LEAN_PATH" in env else []))
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "paper/CheckPlan.lean", str(path)]
    result = subprocess.run(cmd, cwd=PAPER.parent, env=env, text=True, capture_output=True)
    if result.returncode != expected:
        raise RuntimeError(f"Unexpected CLI status {result.returncode}\n{result.stdout}\n{result.stderr}")
    return json.loads(result.stdout) if expected != 2 else result.stderr


def main():
    star_file = PAPER / "data/star.json"
    a = json.loads(star_file.read_text(encoding="utf-8"))
    cases = [a]
    failures = [dict(policy="paired"), dict(capacity=1), dict(extra=2412),
                dict(extended=False), dict(hops=9)]
    cases += [dict(a, **change) for change in failures]
    for i, key, t in [(2, "switchAt", 0), (3, "switchAt", 2), (3, "latest", 2),
                      (1, "earliest", 1), (2, "switchAt", 2)]:
        b = deepcopy(a)
        b["sites"][i][key] = t
        cases.append(b)
    with (PAPER.parent / "examples/algorithm-results.csv").open(encoding="utf-8") as f:
        profiles = {row["profile"]: int(row["signature_B"]) for row in csv.DictReader(f)}
    cases += [dict(a, profile=name) for name in profiles]
    expected = [True] + [False]*10 + [2052 + 8*(28+w) <= 65535 for w in profiles.values()]
    # Pairing at A removes both cycles. Pairing at B alone leaves A-C.
    b = deepcopy(a)
    b.update(policy="bridge-first", extra=1656, capacity=1)
    b["feeds"] = [dict(source=64496+x, receiver=64496+y, delay=1)
                  for x, y in [(0, 1), (0, 2), (1, 0), (2, 0)]]
    for v, t in zip(b["sites"], (2, 0, 1, 3)):
        v["switchAt"] = t
    second = json.loads((PAPER / "data/bridge.json").read_text(encoding="utf-8"))
    if second != dict(b, pairedSenders=[64496]):
        raise ValueError("The two-cycle JSON differs from the manuscript")
    cases.extend([b, second, dict(b, pairedSenders=[64497]),
                  dict(b, pairedSenders=[]), dict(b, extra=1657), dict(b,policy="paired")])
    expected.extend([True, True, False, False, False, True])
    # Feasibility alone is insufficient: the fourth site can be moved to
    # index 2 when all three senders fit at zero. Also cover the H=0 case
    # and the explicit omission of an exponential check on larger files.
    slow = dict(deepcopy(a), capacity=3)
    slow["sites"][2]["switchAt"] = 0
    zero = dict(deepcopy(a), feeds=[], capacity=4)
    for v in zero["sites"]:
        v.update(earliest=0, latest=0, switchAt=0)
    large = dict(deepcopy(zero), capacity=5)
    large["sites"].append(dict(id=64500, earliest=0, latest=0, switchAt=0))
    cases.extend([slow, zero, large])
    optima = [True if ok else None for ok in expected] + [False, True, True]
    expected.extend([True, True, True])
    contention = json.loads((PAPER / "data/contention.json").read_text(encoding="utf-8"))
    if contention != example("contention"):
        raise ValueError("The five-site example has changed")
    if json.loads((PAPER / "data/barriers.json").read_text(encoding="utf-8")) != example("barriers", 1):
        raise ValueError("The eight-site example has changed")
    groups = [2, 3, 8, 64]
    layers = [1, 2, 3, 18, 100]
    extended = [contention, example("line", 5000)] + [example("forest", q) for q in groups]
    extended.extend(example("barriers", n) for n in layers)
    cases.extend(extended)
    expected.extend([True]*len(extended))
    optima.extend([True]*(2+len(groups)) + [None]*len(layers))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "plans.json"
        path.write_text(json.dumps(cases), encoding="utf-8")
        got = run_plan(path, expected=1)
        if [x["accepted"] for x in got] != expected:
            raise ValueError("Changed acceptance on submitted schedules")
        if [x["optimal"] for x in got] != optima:
            raise ValueError("Changed optimality verdicts")
        for j, kind in [(1,"precedence"), (2,"capacity"), (3,"endpoint"), (7,"delay"), (8,"window")]:
            if got[j]["firstIssue"]["kind"] != kind:
                raise ValueError(f"Wrong witness at request {j}")
        if got[7]["firstIssue"]["shortBy"] != 1 or got[2]["firstIssue"]["count"] != 2:
            raise ValueError("Wrong count or time difference")
        checks = [(2, 3, 3, "bound"), (4999, 4999, 4999, "bound")]
        checks.extend((q*q+2*q-2, 2*q*q-1, 2*q*q-1, "bound") for q in groups)
        checks.extend((5*n-2, 5*n-2, 6*n-2, "unresolved") for n in layers)
        for row, test in zip(got[-len(extended):], checks):
            if (row["groupedBound"], row["lowerBound"], row["lastSwitch"], row["optimalityCheck"]) != test:
                raise ValueError(f"Wrong completion result {row}")
        for i, (v, r) in enumerate(zip(cases, got)):
            if (r["firstIssue"] is None) != expected[i]:
                raise ValueError(f"Unexpected nonempty or empty diagnostic list at {i}")
            w = r["intervalWitness"]
            width = (w["count"]-1)//v["capacity"] if v["capacity"] else 0
            if not 1 <= w["count"] <= len(v["sites"]) or w["bound"] != w["start"] + w["tail"] + width:
                raise ValueError(f"Incorrect interval witness at {i}")
            if r["lowerBound"] != max(r["groupedBound"], w["bound"]):
                raise ValueError(f"Wrong combination of lower bounds at {i}")
            if r["accepted"] and r["lowerBound"] > r["lastSwitch"]:
                raise ValueError(f"Bound exceeds an accepted deadline at {i}")
            s, e, h = profiles[v["profile"]], v["extra"], v["hops"]
            if (r["beforeBytes"], r["afterBytes"], r["pairedBytes"]) != (
                    52+e+100*h, 52+e+(28+s)*h, 55+e+(122+s)*h):
                raise ValueError(f"Byte calculation mismatch at input {i}")
        b = deepcopy(a)
        b["feeds"][0]["source"] = 64501
        path.write_text(json.dumps(b), encoding="utf-8")
        if "unknown endpoint" not in run_plan(path, expected=2):
            raise ValueError("Failed to recognize an out-of-scope feed")
        for plan in (dict(a, pairedSenders=[]), dict(second, pairedSenders=[64496, 64496]),
                     dict(second, pairedSenders=[64501])):
            path.write_text(json.dumps(plan), encoding="utf-8")
            if "pairedSenders" not in run_plan(path, expected=2):
                raise ValueError("Invalid paired sender specification")
        for plan, message in [(dict(a, feeds=a["feeds"]*2), "one feed per pair"),
                              (dict(a, sites=a["sites"]*2), "distinct site IDs")]:
            path.write_text(json.dumps(plan), encoding="utf-8")
            if message not in run_plan(path, expected=2):
                raise ValueError("Duplicate identifier was accepted")
    print("Checked 17 profiles, six placements, five diagnostic categories and six input errors.")
    print("Verified a 5,000-site line, five-site contention, four forests and five layered cases.")


if __name__ == "__main__":
    main()
