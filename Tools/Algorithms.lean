import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NetworkPQC.PQC.Requirements
import NetworkPQC.BGP.Profiles
import NetworkPQC.DNSSEC.Algorithms.Main
import NetworkPQC.TLS.Algorithms.Main
import NetworkPQC.QUIC.Algorithms.Main
import NetworkPQC.IKEv2.Algorithms.Comparison
import NetworkPQC.SSH.Algorithms.Main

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

/- One additional KEM after Curve25519. The sole difference between the
four AUTH settings is the raw signature in each of two 256-byte bodies. -/
structure IKE where
  name : String
  hypothetical : Bool
  auth : String
  authBytes : Nat
  request : Nat
  response : Nat
  reqCount : Nat
  respCount : Nat
  authCount : Nat
  peak : Nat
  total : Nat
  deriving ToJson

open NetworkPQC.IKEv2.Algorithms in
def ikeRow (s : Option Sig) (k : KEM) : IKE :=
  let name := match k with
    | .ml512 => "ML-KEM-512" | .ml768 => "ML-KEM-768" | .ml1024 => "ML-KEM-1024"
    | .hqc1 => "HQC-1" | .hqc3 => "HQC-3" | .hqc5 => "HQC-5"
  let request := k.ke .request
  let response := k.ke .response
  ⟨name,!k.ml,(s.map Sig.name).getD "base",Comparison.body s,sk + request,sk + response,
    Comparison.pieces request,Comparison.pieces response,Comparison.pieces (Comparison.body s),
    Comparison.peak s k,Comparison.total s k⟩

def ikeRows :=
  IKEv2.Algorithms.Comparison.auths.flatMap fun s =>
    IKEv2.Algorithms.KEM.all.map (ikeRow s)

def ikeCsv : String :=
  let header := "kem,hypothetical,auth,auth_inner_B,unfragmented_req_B,unfragmented_resp_B,req_count,resp_count,auth_count_per_direction,max_count,datagrams"
  String.intercalate "\n" (header :: ikeRows.map fun r =>
    String.intercalate "," [r.name,toString r.hypothetical,r.auth,toString r.authBytes,
      toString r.request,toString r.response,toString r.reqCount,toString r.respCount,
      toString r.authCount,toString r.peak,toString r.total])

/-- Keep the client preference order from the SSH example. The legacy
sntrup761 name is a separate negotiation identifier in the same group. -/
structure SSHRow where
  name : String
  family : String
  hybrid : Bool
  client : Nat
  server : Nat
  init : Nat
  reply : Nat
  deriving ToJson

open NetworkPQC.SSH.Algorithms in
def sshRows : List SSHRow :=
  Examples.full.methods.map fun m =>
    let family := match m.group with
      | .mlkem => "ML-KEM" | .sntrup => "sntrup761" | .classical => "classical"
    let size := m.payload .mldsa44Ed25519
    ⟨m.name,family,m.hybrid,m.fields.init,m.fields.reply,size.init,size.reply⟩

def sshCsv : String :=
  let header := "method,group,hybrid,client_field_B,server_field_B,init_payload_B,reply_payload_B"
  String.intercalate "\n" (header :: sshRows.map fun r =>
    String.intercalate "," [r.name,r.family,toString r.hybrid,toString r.client,
      toString r.server,toString r.init,toString r.reply])

def exchanges := (Json.mkObj [("ike",toJson ikeRows),("ssh",toJson sshRows)]).compress

def checkExchanges (page : String) : IO Unit := do
  unless page.contains ("id=\"exchanges\">" ++ exchanges ++ "</script>") do
    throw (IO.userError "Refresh the KEM tables using --kex-json")
  for (file,expected) in [("ikev2",ikeCsv),("ssh",sshCsv)] do
    let path := "examples/" ++ file ++ "-results.csv"
    unless (← IO.FS.readFile path) == expected ++ "\n" do
      throw (IO.userError s!"Refresh {path} using --{file}-csv")
  unless ikeRows.length == 24 && sshRows.length == 6 &&
      ikeRows.all (fun r => r.total == 2 + r.reqCount + r.respCount + 2 * r.authCount &&
        r.peak == max r.authCount (max r.reqCount r.respCount)) &&
      sshRows.all (fun r => r.init == 5 + r.client && r.reply == 3895 + r.server) do
    throw (IO.userError "Inconsistent KEM comparison")
  IO.println "Checked 6 IKEv2 KEMs with 4 AUTH settings and 6 SSH methods."

def selfTest : IO Unit := do
  let page ← IO.FS.readFile "docs/algorithms-lab.html"
  checkExchanges page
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
  | ["--kex-json"] => IO.println exchanges
  | ["--ikev2-csv"] => IO.println ikeCsv
  | ["--ssh-csv"] => IO.println sshCsv
  | [] | ["--csv"] => IO.println csv
  | _ =>
    IO.eprintln "lake env lean --run Tools/Algorithms.lean [--csv | --json | --kex-json | --ikev2-csv | --ssh-csv | --test]"
    return 1
  return 0
