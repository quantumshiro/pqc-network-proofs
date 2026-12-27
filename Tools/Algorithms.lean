import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NetworkPQC.PQC.Requirements
import NetworkPQC.BGP.Profiles
import NetworkPQC.DNSSEC.Algorithms.Main
import NetworkPQC.TLS.Algorithms.Main
import NetworkPQC.QUIC.Algorithms.Main

/-! Emit the reference data for the offline comparison. These examples
have separate transport and authentication assumptions per protocol. -/

namespace AlgorithmCLI

open Lean NetworkPQC NetworkPQC.PQC NetworkPQC.QUIC.Algorithms

structure Variant where
  label : String
  hypothetical : Bool
  flight : Exchange

open NetworkPQC.TLS.Algorithms.Scenario in
def variants : List Variant :=
  let hybrid := fun g => other.single (Hybrid.shares g)
  let hqc := fun g => other.single (HQC.hypothetical g 32)
  [⟨"X25519MLKEM768",false,hybrid .x25519MLKEM768⟩,
   ⟨"SecP256r1MLKEM768",false,hybrid .secP256r1MLKEM768⟩,
   ⟨"SecP384r1MLKEM1024",false,hybrid .secP384r1MLKEM1024⟩,
   ⟨"X25519MLKEM768 + SecP256r1MLKEM768 → X25519MLKEM768",false,
     other.offered [.x25519MLKEM768,.secP256r1MLKEM768] .x25519MLKEM768⟩,
   ⟨"HQC-1 + 32 B",true,hqc .hqc1⟩,⟨"HQC-3 + 32 B",true,hqc .hqc3⟩,
   ⟨"HQC-5 + 32 B",true,hqc .hqc5⟩]

structure Flight where
  label : String
  hypothetical : Bool
  clientHello : Nat
  received : Nat
  sent : Nat
  extraInput : Nat
  extraHello : Nat
  fits : Bool
  deriving ToJson

open NetworkPQC.TLS.Algorithms.Scenario in
def flight (v : Variant) (auth : Nat) : Flight :=
  let x := v.flight.addAuth auth
  ⟨v.label,v.hypothetical,x.client,x.received path,(x.response path).sum,
    x.shortfall path,x.minimumClient path - x.client,x.fits path⟩

structure Chain where
  certificate : Nat
  proof : Nat
  total : Nat
  records : Nat
  flights : List Flight
  deriving ToJson

def chain (c : TLS.Algorithms.Chain) : Chain :=
  ⟨c.certificate,c.certificateVerify,c.authBytes,
    (TLS.Algorithms.Records.pack c.authBytes).length,variants.map (flight · c.authBytes)⟩

structure Row where
  name : String
  draft : Bool
  key : Nat
  signature : Nat
  bgp : List Nat
  answer : Nat
  ds : Nat
  dnskey : Nat
  rollover : Nat
  direct : Chain
  intermediate : Chain
  deriving ToJson

def row (a : Sig) : Row :=
  let dns := DNSSEC.Algorithms.Scenario.row a
  ⟨a.name,a.draft,a.pkBytes,a.bytes,BGP.Profiles.row a.bytes,
    dns.answer,dns.ds,dns.dnskey,dns.overlap,
    chain (TLS.Algorithms.Scenario.direct a),chain (TLS.Algorithms.Scenario.throughCA a)⟩

def table := Sig.all.map row
def data := (toJson table).compress

def csv : String := Id.run do
  let mut rows := #["profile,draft,public_key_B,signature_B,bgp_basic_hops,bgp_basic_dual_hops,bgp_extended_hops,bgp_extended_dual_hops,dns_answer_B,dns_ds_B,dns_key_B,dns_rollover_B,intermediates,tls_certificate_B,tls_verify_B,tls_auth_B,tls_records,quic_variant,hypothetical_shares,client_hello_B,received_B,sent_B,extra_received_B,extra_hello_B,within_3x"]
  for r in table do
    for (n,c) in [(0,r.direct),(1,r.intermediate)] do
      for f in c.flights do
        let fields := [r.name,toString r.draft,toString r.key,toString r.signature] ++
          r.bgp.map toString ++ [toString r.answer,toString r.ds,toString r.dnskey,
          toString r.rollover,toString n,toString c.certificate,toString c.proof,
          toString c.total,toString c.records,f.label,toString f.hypothetical,
          toString f.clientHello,toString f.received,toString f.sent,toString f.extraInput,
          toString f.extraHello,toString f.fits]
        rows := rows.push (String.intercalate "," fields)
  return String.intercalate "\n" rows.toList

def selfTest : IO Unit := do
  let page ← IO.FS.readFile "docs/algorithms-lab.html"
  unless page.contains ("id=\"protocols\">" ++ data ++ "</script>") do
    throw (IO.userError "Refresh the comparison table using --json")
  let published ← IO.FS.readFile "examples/algorithm-results.csv"
  unless published == csv ++ "\n" do
    throw (IO.userError "Refresh examples/algorithm-results.csv using --csv")
  unless table.length == 17 && (csv.splitOn "\n").length == 239 do
    throw (IO.userError "Missing cross-protocol comparison")
  for r in table do
    for c in [r.direct,r.intermediate] do
      unless c.certificate + c.proof == c.total &&
          c.flights.all (fun f => f.fits == (f.extraInput == 0) &&
            f.fits == (f.extraHello == 0) && f.fits == decide (f.sent ≤ 3 * f.received)) do
        throw (IO.userError s!"Inconsistent comparison for {r.name}")
  IO.println "Checked all 17 signature profiles, 2 TLS chains and 7 QUIC flight examples."

end AlgorithmCLI

open AlgorithmCLI in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--test"] => selfTest
  | ["--json"] => IO.println data
  | [] | ["--csv"] => IO.println csv
  | _ =>
    IO.eprintln "lake env lean --run Tools/Algorithms.lean [--csv | --json | --test]"
    return 1
  return 0
