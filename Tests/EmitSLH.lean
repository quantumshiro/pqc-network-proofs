import NetworkPQC.BGP.SLHSender

/-!
One reproducible, local BGPsec UPDATE for OpenSSL to verify. All key-generation
seeds and signing coins are PUBLIC test inputs. Never use them for real keys.
-/

open NetworkPQC NetworkPQC.BGP NetworkPQC.Octets NetworkPQC.PQC

namespace EmitSLH

open BGP.SLH.Sender

def testBytes (start : Nat) {n : Nat} : SLHDSA.Bytes n :=
  Vector.ofFn fun i => UInt8.ofNat (start + i.val)

def fixture (h : SLHHash) (p : SLHSet) : Credential h p × Coins h p := by
  cases h <;> cases p <;>
    exact (⟨1, testBytes 0, testBytes 32, testBytes 64⟩, fun _ _ => testBytes 96)

def net : Prefix := ⟨.ipv4, [192, 0, 2].flatMap fun x : Nat =>
  (List.range 8).reverse.map (x.testBit ·)⟩

def emit (dir : System.FilePath) (h : SLHHash) (p : SLHSet) : IO Unit := do
  let alg := Sig.slh h p
  let s : Session := ⟨64497, 64496, true, true⟩
  let (t, coins) := fixture h p
  let store : Store h p := fun a => if a == s.peer then some t else none
  let start ← IO.monoMsNow
  let pk := publicBytes h p t
  unless pk.length == alg.pkBytes do throw (IO.userError "Wrong public key length")
  let keyed ← IO.monoMsNow
  let u := Export.generate (signer h p store coins) .pqOnly net s.receiver [{asn := s.peer}]
  let [j] := u.work s.receiver .pq | throw (IO.userError "Expected one verification job")
  unless j.signer == s.peer && j.segment.ski == t.ski && j.segment.sig.length == alg.bytes do
    throw (IO.userError "Unexpected signer, key ID or signature length")
  let signed ← IO.monoMsNow
  let db : Snapshot Bytes := fun _ => ⟨true, [⟨net, 24, s.peer⟩], [⟨s.peer, t.ski, pk⟩]⟩
  let frame : Packet.Frame := ⟨u, [192, 0, 2, 1]⟩
  let wire := frame.bytes
  let c := BGP.SLH.crypto h p
  unless Packet.receive c .pqOnly db s wire == some frame &&
      (Packet.receive c .pqOnly db {s with extended := false} wire).isNone do
    throw (IO.userError "Unexpected UPDATE admission result")
  let checked ← IO.monoMsNow
  IO.FS.writeBinFile (dir / "key.raw") pk.toByteArray
  IO.FS.writeBinFile (dir / "signed.msg") (Wire.encode j.msg).toByteArray
  IO.FS.writeBinFile (dir / "signature.raw") j.segment.sig.toByteArray
  IO.FS.writeBinFile (dir / "update.bin") wire.toByteArray
  IO.println (s!"{alg.name}  public key {keyed - start} ms  " ++
    s!"generate {signed - keyed} ms  receive {checked - signed} ms")

end EmitSLH

def main (args : List String) : IO Unit := do
  let [dir, name] := args | throw (IO.userError "Expected output directory and profile")
  let some (.slh h p) := Sig.parse name | throw (IO.userError "Expected an SLH-DSA profile")
  EmitSLH.emit dir h p
