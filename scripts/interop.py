#!/usr/bin/env python3
"""Local OpenSSL ↔ pure Lean tests for a synthetic, two-hop PQ UPDATE."""
import os
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OPENSSL = os.environ.get("OPENSSL", "openssl")
# variant, public key bytes, signature bytes, final arc of the NIST algorithm OID
SETS = ((44, 1312, 2420, 17), (65, 1952, 3309, 18), (87, 2592, 4627, 19))


def openssl(folder, *args):
    return subprocess.run(
        [OPENSSL, *args], cwd=folder, check=True, stdout=subprocess.PIPE
    ).stdout


def spki_header(pk_len, arc):
    # DER SubjectPublicKeyInfo with absent parameters and zero unused bits.
    oid = bytes.fromhex("300b06096086480165030403") + bytes([arc])
    bits = bytes.fromhex("0382") + struct.pack(">H", pk_len + 1) + b"\x00"
    return b"\x30\x82" + struct.pack(">H", pk_len + len(oid + bits)) + oid + bits


def context(variant):
    return f"context-string:networkPQC/BGPsec/ML-DSA-{variant}/v1"


def sign(folder, name, msg, variant, pk_len, sig_len, arc):
    # Each ephemeral key is private to a temporary directory. Only the public
    # key, signing input and signature are needed by Lean.
    key = f"{name}.key"
    openssl(folder, "genpkey", "-algorithm", f"ML-DSA-{variant}", "-out", key)
    spki = openssl(folder, "pkey", "-in", key, "-pubout", "-outform", "DER")
    if spki[:-pk_len] != spki_header(pk_len, arc):
        raise ValueError("Unexpected public key encoding")
    (folder / f"{name}.pk").write_bytes(spki[-pk_len:])
    (folder / f"{name}.msg").write_bytes(msg)
    sig = openssl(folder, "pkeyutl", "-sign", "-rawin", "-inkey", key,
                  "-pkeyopt", context(variant), "-in", f"{name}.msg")
    (folder / key).unlink()
    if len(sig) != sig_len:
        raise ValueError("Unexpected ML-DSA signature length")
    (folder / f"{name}.sig").write_bytes(sig)
    return sig


def classical_sign(folder, name, msg):
    """Finite ECDSA fixtures used as the classical verifier in the Lean test."""
    key = f"{name}.key"
    openssl(folder, "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256",
            "-out", key)
    openssl(folder, "pkey", "-in", key, "-pubout", "-out", f"{name}.pem")
    pub = openssl(folder, "pkey", "-in", key, "-pubout", "-outform", "DER")
    (folder / f"{name}.pk").write_bytes(pub)
    (folder / f"{name}.msg").write_bytes(msg)
    openssl(folder, "dgst", "-sha256", "-sign", key, "-out", f"{name}.sig", f"{name}.msg")
    (folder / key).unlink()
    openssl(folder, "dgst", "-sha256", "-verify", f"{name}.pem",
            "-signature", f"{name}.sig", f"{name}.msg")
    return (folder / f"{name}.sig").read_bytes()


def segment(ski, sig):
    return ski.to_bytes(20, "big") + struct.pack(">H", len(sig)) + sig


def block(suite, payload):
    return struct.pack(">HB", 3 + len(payload), suite) + payload


def update(path):
    reach = bytes.fromhex("0001 01 04 c0000201 00 18 c00002")
    attrs = bytes.fromhex("40 01 01 00 80 0e") + bytes([len(reach)]) + reach
    attrs += bytes.fromhex("90 21") + struct.pack(">H", len(path)) + path
    header = b"\xff" * 16 + struct.pack(">HBHH", 23 + len(attrs), 2, 0, len(attrs))
    return header + attrs


def generate(folder, params):
    # Independent encoding of RFC 8205 Figure 9 for 192.0.2.0/24. Use a
    # documentation suite code and two synthetic, fixed-width key IDs.
    folder.mkdir()
    tail = bytes.fromhex("fb 0001 01 18 c00002")
    origin = struct.pack(">BBI", 1, 0, 64496)
    transit = struct.pack(">BBI", 1, 0, 64497)
    m1 = struct.pack(">I", 64497) + origin + tail
    sig1 = sign(folder, "origin", m1, *params)
    previous = segment(1, sig1)
    m2 = struct.pack(">I", 64498) + previous + transit + origin + tail
    sig2 = sign(folder, "transit", m2, *params)
    # Independently assemble the complete UPDATE, without a network socket.
    pq = block(0xFB, segment(2, sig2) + previous)
    path = struct.pack(">H", 14) + transit + origin
    (folder / "update.bin").write_bytes(update(path + pq))

    classic_tail = bytes.fromhex("01 0001 01 18 c00002")
    first = struct.pack(">I", 64497) + origin + classic_tail
    prev = segment(3, classical_sign(folder, "oldOrigin", first))
    second = struct.pack(">I", 64498) + prev + transit + origin + classic_tail
    old = block(1, segment(4, classical_sign(folder, "oldTransit", second)) + prev)
    (folder / "dual.bin").write_bytes(update(path + old + pq))


def verify(folder, variant, pk_len, sig_len, arc):
    origin = struct.pack(">BBI", 1, 0, 64496)
    transit = struct.pack(">BBI", 1, 0, 64497)
    tail = bytes.fromhex("fb 0001 01 18 c00002")
    previous = b""
    for name, ski, target, suffix in (
        ("leanOrigin", 1, 64497, origin),
        ("leanTransit", 2, 64498, transit + origin),
    ):
        pub = (folder / f"{name}.pk").read_bytes()
        sig = (folder / f"{name}.sig").read_bytes()
        if len(pub) != pk_len or len(sig) != sig_len:
            raise ValueError("Unexpected output sizes from Lean")
        expected = struct.pack(">I", target) + previous + suffix + tail
        if expected != (folder / f"{name}.msg").read_bytes():
            raise ValueError("Unexpected signing input from Lean")
        (folder / f"{name}.spki").write_bytes(spki_header(pk_len, arc) + pub)
        openssl(folder, "pkeyutl", "-verify", "-rawin", "-pubin", "-keyform", "DER",
                "-inkey", f"{name}.spki", "-in", f"{name}.msg", "-sigfile", f"{name}.sig",
                "-pkeyopt", context(variant))
        previous = segment(ski, sig) + previous
    path = struct.pack(">H", 14) + transit + origin
    if (folder / "lean.bin").read_bytes() != update(path + block(0xFB, previous)):
        raise ValueError("Unexpected two-hop UPDATE from Lean")
    print(f"ML-DSA-{variant}  Lean → OpenSSL OK (both hops, complete UPDATE)")


def main():
    subprocess.run(["lake", "build", "NetworkPQC.BGP.Sender", "NetworkPQC.BGP.Ingress",
                    "NetworkPQC.BGP.Receipts"],
                   cwd=ROOT, check=True)
    print(openssl(ROOT, "version").decode().strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="networkPQC-") as tmp:
        for params in SETS:
            generate(Path(tmp) / str(params[0]), params)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "--run", "Tests/Interop.lean", tmp],
                       cwd=ROOT, check=True)
        for params in SETS:
            verify(Path(tmp) / str(params[0]), *params)


if __name__ == "__main__":
    main()
