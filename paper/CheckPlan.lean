import Bridge
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

/-! Check the concrete schedule exported by the manuscript explorer.
The CLI and JSON parser are convenience code. The core Boolean decision
is characterized by Paper.Windows.schedule_iff. For up to four sites we
also test minimal completion time with Paper.Windows.optimal_iff. -/
open Lean NetworkPQC.Migration NetworkPQC.BGP.Algorithms NetworkPQC.PQC

namespace PlanFile

structure Site where
  id : Nat
  earliest : Nat
  latest : Nat
  switchAt : Nat
  deriving FromJson

structure Link where
  source : Nat
  receiver : Nat
  delay : Nat
  deriving FromJson

structure Request where
  format : String
  profile : String
  hops : Nat
  extra : Nat
  extended : Bool
  policy : String
  pairedSenders : Option (List Nat) := none
  visibility : String
  capacity : Nat
  sites : List Site
  feeds : List Link
  deriving FromJson

def atSite (sites : List Site) (field : Site → Nat) (x : Nat) : Nat :=
  ((sites.find? (fun s => s.id == x)).map field).getD 0

def examine (a : Request) : Except String Json := do
  unless a.format == "pqc-network-proofs/1" do throw "unknown format"
  let some target := Sig.parse a.profile | throw "unknown signature profile"
  unless a.hops > 0 do throw "expected a positive segment count"
  unless ["paired", "sender-first", "bridge-first"].contains a.policy do throw "unknown policy"
  unless ["atomic", "partial"].contains a.visibility do throw "unknown visibility"
  let ids := a.sites.map Site.id
  unless !ids.isEmpty && ids.Nodup && ids.all (fun i => 0 < i && i < 4294967295) do
    throw "expected nonempty, distinct site IDs in 1..4294967294"
  if let some senders := a.pairedSenders then
    unless a.policy == "bridge-first" && senders.Nodup && senders.all (ids.contains ·) do
      throw "pairedSenders needs bridge-first and distinct in-scope senders"
  let keys : List (Nat × Nat) := a.feeds.map (fun e => (e.source,e.receiver))
  unless keys.Nodup do throw "use one feed per pair and its maximum delivery delay"
  let U := ids.toFinset
  let senders := a.pairedSenders.getD ids
  let workload := fun (x y : Nat) => Work.mk x y a.hops a.extra a.extended (senders.contains x) none
  let tests : List (Test Nat) := a.feeds.map fun e =>
    let test := (workload e.source e.receiver).entry target
    if a.policy == "sender-first" then Paper.Policy.permissive test
    else if a.policy == "bridge-first" then Paper.Policy.bridgeFirst test
    else test
  unless ∀ e ∈ tests, e.left ∈ U ∧ e.right ∈ U do
    throw "feed has an unknown endpoint"
  let D := fun e : Test Nat =>
    ((a.feeds.find? (fun f => f.source == e.left && f.receiver == e.right)).map Link.delay).getD 0
  let expose := a.visibility == "partial"
  let r := atSite a.sites Site.earliest
  let due := atSite a.sites Site.latest
  let t := atSite a.sites Site.switchAt
  let ok := Paper.Windows.checkSchedule tests U D expose a.capacity r due t
  -- Rank enumeration is exponential. Keep larger submissions on the
  -- direct feasibility check and report no claim about optimality.
  let optimum := if ok && ids.length ≤ 4 then
      toJson (Paper.Windows.checkOptimal tests ids D expose a.capacity r due t)
    else Json.null
  let w := workload 64496 64497
  return Json.mkObj [
    ("accepted",toJson ok),
    ("optimal",optimum),
    ("beforeBytes",toJson (w.single 72)),
    ("afterBytes",toJson (w.single target.bytes)),
    ("pairedBytes",toJson (w.paired target)),
    ("draftLengthsOnly",toJson target.draft),
    ("endpointsFit",toJson (endpoints tests)),
    ("lastSwitch",toJson (U.sup t))]

def run (input : String) : Except String (List Json) := do
  let json ← Json.parse input
  if let .arr rows := json then
    return ← rows.toList.mapM (fun row => do examine (← fromJson? row))
  return [← examine (← fromJson? json)]

end PlanFile

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "Expected a JSON file"; return 2
  match PlanFile.run (← IO.FS.readFile file) with
  | .error msg => IO.eprintln msg; return 2
  | .ok [] => IO.eprintln "Empty input"; return 2
  | .ok rows =>
    IO.println (toJson rows).compress
    return if rows.all (fun row => (row.getObjValAs? Bool "accepted").toOption == some true)
      then 0 else 1
