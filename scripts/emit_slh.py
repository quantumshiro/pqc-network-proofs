#!/usr/bin/env python3
"""Optional reverse test: Lean/VCVio signs one synthetic hop, OpenSSL verifies."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time

from interop import block, segment, update
from interop_slh import FAMILIES, ROOT, SETS, openssl, spki_header, verify

PROFILES = {
    f"SLH-DSA-{family}-{suffix}": (pk, sig, base + i, other + i)
    for family, base, other in FAMILIES
    for i, (suffix, pk, sig) in enumerate(SETS)
}
DEFAULT = ("SLH-DSA-SHA2-128f", "SLH-DSA-SHAKE-128f")


def profile(name):
    if name not in PROFILES:
        raise argparse.ArgumentTypeError(f"unknown profile {name!r}, use one of {', '.join(PROFILES)}")
    return name


def check(folder, name):
    pk_size, sig_size, arc, other_arc = PROFILES[name]
    pk = (folder / "key.raw").read_bytes()
    msg, sig = folder / "signed.msg", folder / "signature.raw"
    raw = sig.read_bytes()
    if len(pk) != pk_size or len(raw) != sig_size:
        raise ValueError(f"{name}: unexpected public key or signature size")
    if pk[:pk_size // 2] != bytes(range(64, 64 + pk_size // 2)):
        raise ValueError(f"{name}: wrong public test seed")

    # Independently reconstruct both the origin signing input and the whole UPDATE.
    hop = struct.pack(">BBI", 1, 0, 64496)
    message = struct.pack(">I", 64497) + hop + bytes.fromhex("fb 0001 01 18 c00002")
    wire = update(struct.pack(">H", 2 + len(hop)) + hop + block(0xFB, segment(1, raw)))
    if msg.read_bytes() != message or (folder / "update.bin").read_bytes() != wire:
        raise ValueError(f"{name}: signing input or UPDATE differs from the Python encoder")

    pub, alt = folder / "public.der", folder / "other.der"
    pub.write_bytes(spki_header(pk_size, arc) + pk)
    alt.write_bytes(spki_header(pk_size, other_arc) + pk)
    context = f"context-string:networkPQC/BGPsec/{name}/v1"
    verify(pub, msg, sig, context)
    verify(alt, msg, sig, context, reject="other SLH hash family")
    verify(pub, msg, sig, context + "-other", reject="other context")
    changed_msg, changed_sig = folder / "changed.msg", folder / "changed.sig"
    changed_msg.write_bytes(struct.pack(">I", 64510) + message[4:])
    changed_sig.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])
    verify(pub, changed_msg, sig, context, reject="other target AS")
    verify(pub, msg, changed_sig, context, reject="modified signature")
    print(f"{name}  PK {len(pk)}  signature {len(raw)}  UPDATE {len(wire)}  OpenSSL OK",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true",
                        help="build and run the compiled Lean sender instead of lean --run")
    parser.add_argument("--all", action="store_true",
                        help="test all 12 FIPS 205 profiles (recommended with --native)")
    parser.add_argument("profiles", type=profile, nargs="*", metavar="PROFILE",
                        help="FIPS 205 names, default: both 128f variants. Slow for s variants.")
    args = parser.parse_args()
    if args.all and args.profiles:
        parser.error("choose --all or individual profiles")
    print(openssl("version").decode().strip(), flush=True)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    target = "emitSLH" if args.native else "NetworkPQC.BGP.SLHSender"
    subprocess.run(["lake", "build", target], cwd=ROOT, env=env, check=True)
    sender = (["lake", "env", str(ROOT / ".lake" / "build" / "bin" / "emitSLH")]
              if args.native else
              ["lake", "env", "lean", "-DwarningAsError=true", "--run", "Tests/EmitSLH.lean"])
    names = list(PROFILES) if args.all else args.profiles or DEFAULT
    for name in names:
        print(f"{name}  generating one hop with public test inputs...", flush=True)
        start = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="networkPQC-emit-slh-") as tmp:
            subprocess.run([*sender, tmp, name], cwd=ROOT, env=env, check=True)
            check(Path(tmp), name)
        print(f"{name}  {time.monotonic() - start:.1f} s", flush=True)


if __name__ == "__main__":
    main()
