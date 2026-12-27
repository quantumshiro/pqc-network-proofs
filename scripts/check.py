#!/usr/bin/env python3
"""Build all project modules, collect axiom dependencies and replay the kernel."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(*args, capture=False, env=None):
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE if capture else None)
    if capture:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interop", action="store_true", help="also check ML-DSA and SLH-DSA with OpenSSL")
    parser.add_argument("--skip-replay", action="store_true", help="omit leanchecker replay")
    args = parser.parse_args()
    run("lake", "build")
    out = run("lake", "env", "lean", "-DwarningAsError=true", "Tests/Audit.lean", capture=True)
    audited = {line.split()[1] for line in out.splitlines() if line.startswith("audited ")}
    expected = {".".join(f.relative_to(ROOT).with_suffix("").parts)
                for f in (ROOT / "NetworkPQC").rglob("*.lean")}
    if missing := expected - audited:
        raise SystemExit("Not imported or no declarations in " + ", ".join(sorted(missing)))
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Tools/Plan.lean", "--test")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Tools/Adoption.lean", "--test")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Tools/Waves.lean", "--test")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Tools/Algorithms.lean", "--test")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "examples/Protocols.lean")
    run(sys.executable, "scripts/verify_waves.py")
    if not args.skip_replay:
        # Limit parallel kernel instances on small machines.
        env = os.environ.copy()
        env.setdefault("LEAN_NUM_THREADS", "2")
        run("lake", "env", "leanchecker", "--verbose", "NetworkPQC", env=env)
    if args.interop:
        run(sys.executable, "scripts/interop.py")
        run(sys.executable, "scripts/interop_slh.py")
    print(f"Checked {len(expected)} source modules.")


if __name__ == "__main__":
    main()
