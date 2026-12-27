#!/usr/bin/env python3
"""Test all pure SLH-DSA profiles on synthetic BGPsec paths through overflow."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from interop import block, segment, update

ROOT = Path(__file__).resolve().parents[1]
OPENSSL = os.environ.get("OPENSSL", "openssl")
# FIPS 205 parameters in NIST CSOR OID order. Lengths are raw octets.
SETS = (("128s", 32, 7856), ("128f", 32, 17088), ("192s", 48, 16224),
        ("192f", 48, 35664), ("256s", 64, 29792), ("256f", 64, 49856))
FAMILIES = (("SHA2", 20, 26), ("SHAKE", 26, 20))


def openssl(*args):
    return subprocess.run([OPENSSL, *args], check=True, stdout=subprocess.PIPE).stdout


def spki_header(size, arc):
    """DER SubjectPublicKeyInfo for 2.16.840.1.101.3.4.3.arc, absent parameters."""
    alg = bytes.fromhex("300b06096086480165030403") + bytes([arc])
    bits = bytes([3, size + 1, 0])  # zero unused bits
    return bytes([0x30, len(alg + bits) + size]) + alg + bits


def verify(pub, msg, sig, context, *, reject=None):
    result = subprocess.run(
        [OPENSSL, "pkeyutl", "-verify", "-rawin", "-pubin", "-keyform", "DER",
         "-inkey", pub, "-in", msg, "-sigfile", sig, "-pkeyopt", context],
        capture_output=True)
    if reject is None:
        if result.returncode != 0:
            raise RuntimeError(f"{msg}: OpenSSL verification failed: {result.stderr.decode()}")
    elif result.returncode != 1 or b"Signature Verification Failure" not in result.stdout:
        # A bad option, unreadable key, or provider error alone is not a negative test.
        raise RuntimeError(f"{msg}: expected explicit signature rejection for {reject}, "
                           f"got exit {result.returncode}: {result.stderr.decode()}")


def sign(folder, n, message, pk_size, sig_size, arc, other_arc):
    """Generate a fresh local key. Export only verified public data to Lean."""
    key, pub, alt = (folder / x for x in ("private.pem", "public.der", "other.der"))
    msg, sig = folder / f"{n}.msg", folder / f"{n}.sig"
    msg.write_bytes(message)
    context = f"context-string:networkPQC/BGPsec/{folder.name}/v1"
    openssl("genpkey", "-algorithm", folder.name, "-out", key)
    try:
        spki = openssl("pkey", "-in", key, "-pubout", "-outform", "DER")
        openssl("pkeyutl", "-sign", "-rawin", "-inkey", key, "-in", msg,
                "-out", sig, "-pkeyopt", context)
    finally:
        key.unlink()
    if spki[:-pk_size] != spki_header(pk_size, arc) or sig.stat().st_size != sig_size:
        raise ValueError(f"{msg}: unexpected SPKI, public key length, or signature length")
    pk = spki[-pk_size:]
    pub.write_bytes(spki)
    verify(pub, msg, sig, context)
    # Keep the raw key, message, signature and context identical. Change only the OID.
    alt.write_bytes(spki_header(pk_size, other_arc) + pk)
    verify(alt, msg, sig, context, reject="other SLH hash family")
    verify(pub, msg, sig, context + "-other", reject="other context")
    raw = sig.read_bytes()
    changed_sig = folder / "changed.sig"
    changed_sig.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])
    verify(pub, msg, changed_sig, context, reject="modified signature")
    changed = folder / "changed.msg"
    changed.write_bytes(struct.pack(">I", 64510) + message[4:])
    verify(pub, changed, sig, context, reject="other target AS")
    if n > 1:
        changed.write_bytes(message[:4] + bytes([message[4] ^ 1]) + message[5:])
        verify(pub, changed, sig, context, reject="modified prior SKI")
    (folder / f"{n}.pk").write_bytes(pk)
    return raw


def generate(folder, pk_size, sig_size, arc, other_arc):
    folder.mkdir()
    # RFC 8205 Figure 9. Each hop signs the preceding signature segment
    # followed by its own path segment and the complete earlier body.
    tail = bytes.fromhex("fb 0001 01 18 c00002")
    body = previous = path = signatures = b""
    for n in range(1, 65535 // sig_size + 2):
        target = 64496 + n
        hop = struct.pack(">BBI", 1, 0, target - 1)
        body = previous + hop + body
        msg = struct.pack(">I", target) + body + tail
        sig = sign(folder, n, msg, pk_size, sig_size, arc, other_arc)
        previous = segment(n, sig)
        signatures = previous + signatures
        path = hop + path
        # Never truncate an overflowing UPDATE or Signature_Block length.
        total = 47 + 2 + len(path) + 3 + len(signatures)
        if total > 65535:
            (folder / "overflow.txt").write_text(str(total))
            return n
        wire = update(struct.pack(">H", 2 + len(path)) + path + block(0xFB, signatures))
        if len(wire) != total:
            raise ValueError(f"{folder.name}: inconsistent UPDATE accounting")
        (folder / f"{n}.bin").write_bytes(wire)
    raise ValueError(f"{folder.name}: expected overflow from signature bytes alone")


def main():
    print(openssl("version").decode().strip(), flush=True)
    subprocess.run(["lake", "build", "NetworkPQC.BGP.SLH", "NetworkPQC.BGP.Reader",
                    "NetworkPQC.BGP.Export"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="networkPQC-slh-") as tmp:
        with ThreadPoolExecutor(max_workers=4) as pool:
            cases = [pool.submit(generate, Path(tmp) / f"SLH-DSA-{family}-{suffix}", pk, sig,
                                 base + i, other + i)
                     for family, base, other in FAMILIES
                     for i, (suffix, pk, sig) in enumerate(SETS)]
            count = sum(case.result() for case in cases)
        env = os.environ.copy()
        env.setdefault("LEAN_NUM_THREADS", "4")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "--run", "Tests/InteropSLH.lean", tmp], cwd=ROOT, env=env, check=True)
        print(f"SLH-DSA: {len(cases)} profiles, {count} OpenSSL signatures, "
              f"{count - len(cases)} complete UPDATEs, {len(cases)} overflows OK")


if __name__ == "__main__":
    main()
