import NetworkPQC.BGP.Export
import NetworkPQC.BGP.Reader
import NetworkPQC.BGP.SLH

/-!
Executable SLH-DSA tests. The largest fitting UPDATE uses VCVio for every
hop. The next hop also runs VCVio, but no oversized message is serialized.
Repeated admission checks use a table of exact OpenSSL-verified tuples.
No test output is imported by the proofs.
-/

open NetworkPQC NetworkPQC.BGP NetworkPQC.Octets NetworkPQC.PQC

namespace InteropSLH

def requireIO (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

def net : Prefix := ⟨.ipv4, [192, 0, 2].flatMap fun x : Nat =>
  (List.range 8).reverse.map (x.testBit ·)⟩

structure Record where
  speaker : Hop
  key : Bytes
  input : Bytes
  segment : Segment Bytes

def load (dir : System.FilePath) (i : Nat) (ext : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / s!"{i}.{ext}")).toList

def signer (rows : List Record) : Export.Signer Bytes := fun l h m => do
  guard (l == .pq && m.lane == .pq)
  let row ← rows.find? (·.speaker == h)
  guard (Wire.encode m == row.input)
  return row.segment

def cache (rows : List Record) : Crypto Bytes Bytes where
  size _ := List.length
  verify pk m sig := m.lane == .pq && rows.any fun row =>
    row.key == pk && row.segment.sig == sig && Wire.encode m == row.input

def snapshot (rows : List Record) : Snapshot Bytes := fun _ =>
  ⟨true, [⟨net, 24, 64496⟩], rows.map fun row =>
    ⟨row.speaker.asn, row.segment.ski, row.key⟩⟩

def flip : Bytes → Bytes
  | [] => []
  | b :: bs => (b ^^^ 1) :: bs

def runCase (root : System.FilePath) (h : SLHHash) (p : SLHSet) : IO String := do
  let alg := Sig.slh h p
  let otherHash := if h == .sha2 then SLHHash.shake else SLHHash.sha2
  let other := Sig.slh otherHash p
  let direct := BGP.SLH.crypto h p
  let dir := root / alg.name
  let cap := capacity true (overhead net 0) [alg.bytes]
  requireIO (capacity false (overhead net 0) [alg.bytes] == 0 && cap > 0)
    s!"{alg.name}: unexpected receive limits"
  let mut rows : List Record := []
  let mut largest := 0
  for i in [:cap+1] do
    let n := i+1
    let label := s!"{alg.name}, path length {n}"
    let pk ← load dir n "pk"
    let sig ← load dir n "sig"
    let msg ← load dir n "msg"
    requireIO (pk.length == alg.pkBytes && sig.length == alg.bytes)
      s!"{label}: key or signature size disagrees with Lean"
    if n == 1 then
      let ctx := BGP.SLH.domain h p
      requireIO (!PQC.SLH.verify otherHash p pk msg ctx sig)
        s!"{label}: VCVio accepted the same bytes with {other.name}"
      requireIO (!PQC.SLH.verify h p pk.tail msg ctx sig &&
        !PQC.SLH.verify h p pk msg ctx sig.tail)
        s!"{label}: VCVio accepted a truncated key or signature"
    let row : Record := ⟨{asn := 64496+i}, pk, msg, ⟨BitVec.ofNat 160 n, sig⟩⟩
    rows := row :: rows
    let c := cache rows
    let db := snapshot rows
    let s : Session := ⟨64496+n, row.speaker.asn, true, true⟩
    let basic := {s with extended := false}
    let u := Export.generate (signer rows) .pqOnly net s.receiver (rows.map (·.speaker))
    requireIO (u.pq == some (rows.map (·.segment)) && layout c s u && evidence c db s u .pq)
      s!"{label}: sender inputs or reconstructed verification jobs do not match OpenSSL"
    let size := u.bytes direct
    requireIO (size == forecast (overhead net 0) [alg.bytes] n &&
      (decide (size ≤ 65535) == decide (n ≤ cap)))
      s!"{label}: length disagrees with capacity"
    requireIO (!admit c .pqOnly db basic u && (admit c .pqOnly db s u == decide (n ≤ cap)))
      s!"{label}: admission disagrees with the receive limit"
    if n > cap then
      -- A complete signed path exists, but its total has no 16-bit representation.
      let measured ← IO.FS.readFile (dir / "overflow.txt")
      requireIO (measured.toNat? == some size) s!"{label}: overflow length mismatch"
      let j :: _ := u.work s.receiver .pq | throw (IO.userError s!"{label}: missing job")
      requireIO (j.check direct (db .pq).keys && !admit direct .pqOnly db s u)
        s!"{label}: expected valid final signature but over-budget UPDATE"
      return s!"{alg.name}  PK {pk.length}  signature {sig.length}  " ++
        s!"max hops {cap}  UPDATE {largest}  overflow {size}"
    else
      let wire ← load dir n "bin"
      let frame : Packet.Frame := ⟨u,[192,0,2,1]⟩
      requireIO (wire == frame.bytes && wire.length == size) s!"{label}: UPDATE mismatch"
      largest := wire.length
      let verifier := if n == cap then direct else c
      requireIO (Packet.receive verifier .pqOnly db s wire == some frame)
        s!"{label}: valid UPDATE rejected"
      requireIO ((Packet.receive c .pqOnly db basic wire).isNone && !admit c .dual db s u)
        s!"{label}: ignored receive limit or missing classical block"
      requireIO (!admit c .pqOnly db {s with receiver := 64510} u)
        s!"{label}: accepted a different target AS"
      let wrong := {row.segment with sig := flip sig}
      let bad := {u with pq := some (wrong :: rows.tail.map (·.segment))}
      let badBytes := Packet.serialize bad frame.nextHop []
      let checkBad := if n == 1 then direct else c
      requireIO ((Packet.receive checkBad .pqOnly db s badBytes).isNone)
        s!"{label}: accepted a changed signature of the same size"
  throw (IO.userError s!"{alg.name}: missing overflow case")

end InteropSLH

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "Expected a fixture directory")
  let mut tasks := #[]
  for alg in Sig.all do
    if let .slh h p := alg then
      tasks := tasks.push (← IO.asTask (InteropSLH.runCase root h p))
  InteropSLH.requireIO (tasks.size == 12) "Expected all 12 SLH-DSA profiles"
  for task in tasks do
    match ← IO.wait task with
    | .ok line => IO.println line
    | .error err => throw err
