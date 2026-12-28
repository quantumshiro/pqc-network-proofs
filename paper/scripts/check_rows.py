"""Stable CSV generation and line-by-line comparison to a Lean replay."""
import argparse
import csv
import io
import os
from pathlib import Path
import subprocess

PAPER = Path(__file__).resolve().parents[1]


def verify(description, csv_name, replay, header, rows):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--write", action="store_true", help=f"regenerate data/{csv_name}")
    parser.add_argument("--lean", action="store_true", help="also compare the Lean replay")
    args = parser.parse_args()
    path = PAPER / "data" / csv_name
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(header)
    data = list(rows())
    writer.writerows(data)
    if args.write:
        path.write_bytes(out.getvalue().encode())
    if path.read_bytes() != out.getvalue().encode():
        raise SystemExit(f"Stale {csv_name}. Run {parser.prog} --write")
    print(f"Verified {len(data)} rows of {csv_name}.")
    if args.lean:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(PAPER / "build"), env.get("LEAN_PATH")]))
        process = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                  "--run", f"paper/{replay}.lean"],
                                 cwd=PAPER.parent, env=env, text=True,
                                 stdout=subprocess.PIPE)
        if process.returncode:
            raise SystemExit(process.stdout or f"{replay} exited {process.returncode}")
        actual = process.stdout.splitlines()
        expected = out.getvalue().splitlines()[1:]
        if actual != expected:
            for i, (a, b) in enumerate(zip(actual, expected), 1):
                if a != b:
                    raise SystemExit(f"{csv_name} row {i}: Lean {a!r}, Python {b!r}")
            raise SystemExit(f"{csv_name}: Lean gave {len(actual)} rows, expected {len(expected)}")
        print(f"Lean agrees on every field of {csv_name}.")
