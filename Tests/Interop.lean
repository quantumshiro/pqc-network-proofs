import NetworkPQC.BGP.Sender
import NetworkPQC.BGP.Ingress
import NetworkPQC.BGP.Receipts

/-!
Executable cross-checks only. The public seed and randomness below are
test fixtures. No run-time result is used as a proof or imported by the library.
-/

open NetworkPQC NetworkPQC.BGP NetworkPQC.Octets

namespace Interop

def requireIO (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

def octetBits (x : Nat) : List Bool := (List.range 8).reverse.map (x.testBit ·)

def net : Prefix := ⟨.ipv4, [192, 0, 2].flatMap octetBits⟩

def load (dir : System.FilePath) (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / name)).toList

def write (dir : System.FilePath) (name : String) (data : Bytes) : IO Unit :=
  IO.FS.writeBinFile (dir / name) data.toByteArray

/-- The two seeds are public and must never be used for real traffic.
Generate the entire route in Lean, with separate per-AS keys. -/
def signFixture (dir : System.FilePath) (a : MLDSA.ParameterSet) (s : Session)
    (path : Path) : IO Unit := do
  let ticket (id : SKI) (offset : Nat) : ML.Sender.Ticket :=
    ⟨id, Vector.ofFn (fun i => UInt8.ofNat (offset + i.val)), Vector.replicate 32 0, 256⟩
  let fromOrigin := ticket 1 0
  let fromTransit := ticket 2 32
  let request : ML.Sender.Requests := fun h _ =>
    if h.asn = 64496 then some fromOrigin
    else if h.asn = 64497 then some fromTransit else none
  let pk1 := ML.Sender.publicBytes a fromOrigin
  let pk2 := ML.Sender.publicBytes a fromTransit
  let db : Snapshot Bytes := fun _ =>
    ⟨true, [⟨net, 24, 64496⟩], [⟨64496, 1, pk1⟩, ⟨64497, 2, pk2⟩]⟩
  let u := Export.generate (ML.Sender.signer a request) .pqOnly net s.receiver path
  let frame : Packet.Frame := ⟨u, [192, 0, 2, 1]⟩
  let [j2, j1] := u.work s.receiver .pq | throw (IO.userError "Test signing did not complete")
  requireIO (Packet.receive (ML.crypto a) .pqOnly db s frame.bytes == some frame)
    "Lean rejected its generated UPDATE"
  -- Re-evaluate the two actual signing inputs under the same test tickets.
  -- The verifier has its own event. Recorded activity is not a policy.
  let log : Measurement.Log Bytes Bytes :=
    ⟨[⟨{asn := 64496}, j1.msg⟩, ⟨{asn := 64497}, j2.msg⟩], [⟨s, db, u⟩]⟩
  let usage := Measurement.observe {64496,64497,64498,64499} {64496,64497,64498}
    [(64498,.pqOnly)] (ML.Sender.signer a request) (ML.crypto a) log
  requireIO (decide (usage.Valid ∧ usage.counts = ⟨3,3,2,1⟩ ∧
    usage.signers = {64496,64497} ∧ usage.verifiers = {64498}))
    "Usage disagrees with local ML-DSA operations"
  requireIO (Measurement.witnessed (ML.crypto a) (ML.Sender.signer a request) log s.receiver net)
    "Exact signing log did not corroborate the received PQ block"
  requireIO (!(Measurement.witnessed (ML.crypto a) (ML.Sender.signer a request)
    {log with signatures := log.signatures.take 1} s.receiver net))
    "An incomplete signing log was treated as a complete match"
  let emptyRequest : ML.Sender.Requests := fun h m =>
    (request h m).map fun t => { t with attempts := 0 }
  requireIO ((Export.build (ML.Sender.signer a emptyRequest) .pq net s.receiver path).isNone)
    "Signing succeeded with no attempts"
  write dir "lean.bin" frame.bytes
  for (name, source, pk, job) in
      [("leanOrigin", fromOrigin, pk1, j1), ("leanTransit", fromTransit, pk2, j2)] do
    let some sig := ML.Sender.runSign a source job.msg
      | throw (IO.userError "Replaying fixed coins failed")
    let some decoded := ML.decodeSig a job.segment.sig
      | throw (IO.userError "Lean could not decode its own signature")
    requireIO (decide (ML.Sender.components a decoded = ML.Sender.components a sig))
      "Signature component round trip failed"
    write dir (name ++ ".pk") pk
    write dir (name ++ ".sig") job.segment.sig
    write dir (name ++ ".msg") (Wire.encode job.msg)

/-- The classical side is a finite table of two triples independently
signed and verified with OpenSSL. The PQ side always runs pure ML-DSA. -/
def dualCase (dir : System.FilePath) (a : MLDSA.ParameterSet) (s : Session)
    (pq : View Bytes) (u : Update Bytes) : IO Unit := do
  let k1 ← load dir "oldOrigin.pk"
  let k2 ← load dir "oldTransit.pk"
  let m1 ← load dir "oldOrigin.msg"
  let m2 ← load dir "oldTransit.msg"
  let sig1 ← load dir "oldOrigin.sig"
  let sig2 ← load dir "oldTransit.sig"
  let verifiedOld (pk m sig : Bytes) :=
    (pk == k1 && m == m1 && sig == sig1) || (pk == k2 && m == m2 && sig == sig2)
  let c := ML.crypto a verifiedOld
  let db : Snapshot Bytes := fun lane =>
    if lane = .pq then pq else
      ⟨true, pq.vrps, [⟨64496, 3, k1⟩, ⟨64497, 4, k2⟩]⟩
  let old : List (Segment Bytes) := [⟨4, sig2⟩, ⟨3, sig1⟩]
  let both : Update Bytes := { u with classical := some old }
  let dual ← load dir "dual.bin"
  let nh : Bytes := [192, 0, 2, 1]
  let frame : Packet.Frame := ⟨both, nh⟩
  requireIO (frame.bytes == dual && dual.length == both.bytes c) "Dual UPDATE mismatch"
  requireIO (Packet.receive c .dual db s dual == some frame) "Valid dual UPDATE rejected"
  let some [transit, origin] := u.pq | throw (IO.userError "Missing PQ segments")
  let wrong : Update Bytes :=
    { both with pq := some [{ transit with sig := transit.sig.drop 1 }, origin] }
  let wrongPacket : Packet.Frame := ⟨wrong, nh⟩
  requireIO (baseline c db (fun _ => true) s wrong == .valid)
    "A valid classical block should suffice in the baseline"
  requireIO (Packet.receive c .legacy db s wrongPacket.bytes == some wrongPacket)
    "Classical block ceased to verify"
  requireIO ((Packet.receive c .dual db s wrongPacket.bytes).isNone)
    "Dual policy accepted an invalid PQ block"
  requireIO ((Packet.receive c .pqOnly db s wrongPacket.bytes).isNone)
    "PQ policy accepted an invalid PQ block"
  let obs : Measurement.Log Bytes Bytes := ⟨[],[⟨s,db,both⟩, ⟨s,db,both⟩]⟩
  let replay := Measurement.observe {64496,64497,64498} {64496,64497,64498}
    [(64498,.legacy)] (fun _ _ _ => none) c obs
  requireIO (decide (replay.Valid ∧ replay.counts = ⟨3,1,0,0⟩))
    "Repeated optional checks inferred signing or enforcement"
  requireIO (!(Measurement.Checking.success c ⟨s,db,wrong⟩))
    "Failed PQ verification counted as use"
  let onlyPQ : Update Bytes :=
    { both with classical := some [⟨4, sig2.drop 1⟩, ⟨3, sig1⟩] }
  requireIO (!(admit c .dual db s onlyPQ) && admit c .pqOnly db s onlyPQ)
    "Invalid classical block handled incorrectly at retirement"
  IO.println s!"ECDSA P-256 + {ML.context a}  {dual.length} bytes  migration checks OK"

def runCase (dir : System.FilePath) (a : MLDSA.ParameterSet) : IO Unit := do
  let pk1 ← load dir "origin.pk"
  let pk2 ← load dir "transit.pk"
  let sig1 ← load dir "origin.sig"
  let sig2 ← load dir "transit.sig"
  let m1 ← load dir "origin.msg"
  let m2 ← load dir "transit.msg"
  let first : Segment Bytes := ⟨1, sig1⟩
  let second : Segment Bytes := ⟨2, sig2⟩
  let s : Session := ⟨64498, 64497, true, true⟩
  let vrp : VRP := ⟨net, 24, 64496⟩
  let db : Snapshot Bytes := fun _ =>
    ⟨true, [vrp], [⟨64496, 1, pk1⟩, ⟨64497, 2, pk2⟩]⟩
  let u : Update Bytes := {
    nlri := net
    path := [{ asn := 64497 }, { asn := 64496 }]
    classical := none
    pq := some [second, first] }
  let c := ML.crypto a
  let reference ← load dir "update.bin"
  let packet := Packet.serialize u [192, 0, 2, 1] []
  requireIO (packet == reference) "Serialized UPDATE differs from Python"
  requireIO (packet.length == u.bytes c) "Wrong UPDATE length"
  let frame : Packet.Frame := ⟨u, [192, 0, 2, 1]⟩
  let receive := Packet.receive c .pqOnly db s
  requireIO (receive reference == some frame) "Canonical UPDATE failed to decode and verify"
  let cfg : Routing.Config Bytes := ⟨db, fun _ _ => ⟨true, true⟩⟩
  let base : Routing.Network Bytes Bytes := Routing.boot (fun _ => .legacy) (fun _ => cfg)
  let slot := (net, 64497)
  let events : Ingress.Inputs Bytes :=
    [(64498, .advance .dual), (64498, .advance .pqOnly), (64498, .announce (slot, reference))]
  let live := Ingress.replay c base events
  let winner := Routing.select (live 64498) net [64497] (fun _ => 0)
  requireIO (winner == some ⟨64497, u⟩) "Post-migration selection failed"
  let restricted : Routing.Config Bytes := ⟨db, fun _ _ => ⟨true, false⟩⟩
  let refresh : Ingress.Inputs Bytes := [(64498, .refresh 1 restricted), (64498, .refresh 2 cfg)]
  let after := Ingress.replay c live refresh
  requireIO (((after 64498).table slot).isNone) "Revoked oversized entry was resurrected"
  requireIO ((Packet.receive c .pqOnly db {s with extended := false} reference).isNone)
    "Reader ignored receive limit"
  requireIO ((receive (reference ++ [0])).isNone) "Reader ignored trailing data"
  requireIO ((receive (reference.dropLast)).isNone) "Reader accepted a truncated UPDATE"
  requireIO ((receive (reference.set 16 0)).isNone) "Reader ignored total message length"
  requireIO ((receive (reference.set 19 1)).isNone) "Reader ignored withdrawal length"
  requireIO ((receive (reference.set 27 0)).isNone) "Reader ignored attribute flags"
  requireIO ((receive (reference.set 46 0)).isNone) "Reader ignored BGPsec path length"
  requireIO ((receive (reference.set 48 0)).isNone) "Reader ignored secure path length"
  requireIO ((receive (reference.set 62 0)).isNone) "Reader ignored signature block length"
  requireIO ((receive (reference.set 63 0)).isNone) "Reader ignored suite ID"
  requireIO ((receive (reference.set 85 0)).isNone) "Reader ignored signature length"
  requireIO ((receive (reference.set 42 1)).isNone) "Reader accepted a changed destination"
  let [j2, j1] := u.work s.receiver .pq | throw (IO.userError "Wrong number of jobs")
  requireIO (Wire.encode j1.msg == m1) "Origin transcript differs from Python"
  requireIO (Wire.encode j2.msg == m2) "Transit transcript differs from Python"
  requireIO (j1.check c (db .pq).keys) "Lean rejected the OpenSSL origin signature"
  requireIO (j2.check c (db .pq).keys) "Lean rejected the OpenSSL transit signature"
  requireIO (admit c .pqOnly db s u) "Lean rejected the two-hop UPDATE"
  requireIO (!(admit c .pqOnly db {s with receiver := 64499} u)) "Wrong target accepted"
  requireIO (!(admit c .pqOnly db {s with extended := false} u)) "Oversized UPDATE accepted"
  requireIO (!(admit c .dual db s u)) "Missing classical block accepted in dual mode"
  requireIO (!(admit c .pqOnly db s {u with path := [{ asn := 64497 }, { asn := 64496, count := 2 }]}))
    "Changed pCount accepted"
  requireIO (!(admit c .pqOnly db s {u with pq := some [second, {first with sig := sig1.drop 1}]}))
    "Truncated signature accepted"
  dualCase dir a s (db .pq) u
  signFixture dir a s u.path
  IO.println s!"{ML.context a}  {u.bytes c} bytes  OpenSSL → Lean OK"

end Interop

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "Expected fixture directory")
  let dir : System.FilePath := root
  Interop.runCase (dir / "44") .MLDSA_44
  Interop.runCase (dir / "65") .MLDSA_65
  Interop.runCase (dir / "87") .MLDSA_87
