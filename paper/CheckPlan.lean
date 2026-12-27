import Intervals
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

/-! Check the concrete schedule exported by the manuscript explorer.
The CLI and JSON parser are convenience code. The core Boolean decision
is characterized by Paper.Windows.faults_iff and each diagnostic by
Paper.Windows.mem_faults. For up to four sites we also test minimal
completion time with Paper.Windows.optimal_iff. On larger instances
Paper.Intervals.tight provides a sufficient check without rank enumeration. -/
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

/-- Report one counterexample in a stable, input-oriented format. This
serialization layer is separate from the proved diagnostic predicate. -/
def describe (a : Request) (D : Test Nat → Nat) (r due t : Nat → Nat)
    (issue : Paper.Windows.Fault Nat) : Json :=
  let timing (kind : String) (x y gap : Nat) := Json.mkObj [
    ("kind",toJson kind), ("earlier",toJson x), ("later",toJson y),
    ("earlierIndex",toJson (t x)), ("laterIndex",toJson (t y)),
    ("minimumGap",toJson gap), ("shortBy",toJson (t x + gap - t y))]
  match issue with
  | .endpoint e => Json.mkObj [
      ("kind",toJson "endpoint"), ("source",toJson e.left), ("receiver",toJson e.right),
      ("beforeFits",toJson e.before), ("afterFits",toJson e.after),
      ("limitBytes",toJson (if a.extended then 65535 else 4096))]
  | .window v => Json.mkObj [
      ("kind",toJson "window"), ("site",toJson v), ("switchAt",toJson (t v)),
      ("earliest",toJson (r v)), ("latest",toJson (due v))]
  | .capacity i n => Json.mkObj [
      ("kind",toJson "capacity"), ("index",toJson i), ("count",toJson n),
      ("capacity",toJson a.capacity)]
  | .precedence x y =>
      timing "precedence" x y (if a.visibility == "partial" && x != y then 1 else 0)
  | .delay e => timing "delay" e.left e.right (D e)

def examine (a : Request) : Except String Json := do
  unless a.format == "pqc-network-proofs/1" do throw "unknown format"
  let some target := Sig.parse a.profile | throw "unknown signature profile"
  unless a.hops > 0 do throw "expected a positive segment count"
  unless ["paired", "sender-first", "bridge-first"].contains a.policy do throw "unknown policy"
  unless ["atomic", "partial"].contains a.visibility do throw "unknown visibility"
  let ids := a.sites.map Site.id
  let sites := Std.HashMap.ofList (a.sites.map fun s => (s.id,s))
  unless !ids.isEmpty && sites.size == ids.length && ids.all (fun i => 0 < i && i < 4294967295) do
    throw "expected nonempty, distinct site IDs in 1..4294967294"
  if let some senders := a.pairedSenders then
    unless a.policy == "bridge-first" && (Std.HashSet.ofList senders).size == senders.length &&
        senders.all (sites.contains ·) do
      throw "pairedSenders needs bridge-first and distinct in-scope senders"
  let delays := Std.HashMap.ofList (a.feeds.map fun e => ((e.source,e.receiver),e.delay))
  unless delays.size == a.feeds.length do throw "use one feed per pair and its maximum delivery delay"
  let senders := Std.HashSet.ofList (a.pairedSenders.getD ids)
  let workload := fun (x y : Nat) => Work.mk x y a.hops a.extra a.extended (senders.contains x) none
  let tests : List (Test Nat) := a.feeds.map fun e =>
    let test := (workload e.source e.receiver).entry target
    if a.policy == "sender-first" then Paper.Policy.permissive test
    else if a.policy == "bridge-first" then Paper.Policy.bridgeFirst test
    else test
  unless tests.all (fun e => sites.contains e.left && sites.contains e.right) do
    throw "feed has an unknown endpoint"
  let D := fun e : Test Nat => delays.getD (e.left,e.right) 0
  let expose := a.visibility == "partial"
  let atSite := fun (field : Site → Nat) (x : Nat) => (sites[x]?.map field).getD 0
  let r := atSite Site.earliest
  let due := atSite Site.latest
  let t := atSite Site.switchAt
  let issues := Paper.Windows.faults tests ids D expose a.capacity r due t
  let ok := issues.isEmpty
  let first := (issues.head?.map (describe a D r due t)).getD Json.null
  let last := ids.foldl (fun acc v => max acc (t v)) 0
  let report := Paper.Intervals.inspect tests ids D expose a.capacity r t
  let lower := report.lower a.capacity
  let wtn := report.witness
  let witness := Json.mkObj [
    ("start",toJson wtn.start), ("tail",toJson wtn.tail), ("count",toJson wtn.count),
    ("bound",toJson (wtn.bound a.capacity))]
  -- A gap above the lower bound alone is inconclusive. Use the exact
  -- search on small inputs even when the lower bound is tight.
  let optimum := if ok && ids.length ≤ 4 then
      toJson (Paper.Windows.checkOptimal tests ids D expose a.capacity r due t)
    else if ok && last == lower then toJson true
    else Json.null
  let method := if !ok then "infeasible" else if ids.length ≤ 4 then "rank"
    else if last == lower then "bound" else "unresolved"
  let w := workload 64496 64497
  return Json.mkObj [
    ("accepted",toJson ok),
    ("firstIssue",first),
    ("optimal",optimum),
    ("optimalityCheck",toJson method),
    ("groupedBound",toJson report.grouped),
    ("intervalWitness",witness),
    ("lowerBound",toJson lower),
    ("beforeBytes",toJson (w.single 72)),
    ("afterBytes",toJson (w.single target.bytes)),
    ("pairedBytes",toJson (w.paired target)),
    ("draftLengthsOnly",toJson target.draft),
    ("endpointsFit",toJson (endpoints tests)),
    ("lastSwitch",toJson last)]

def run (input : String) : Except String (List Json) := do
  let json ← Json.parse input
  if let .arr rows := json then
    return ← rows.toList.mapM (fun row => do examine (← fromJson? row))
  return [← examine (← fromJson? json)]

end PlanFile

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "Expected a JSON file"; return 2
  let input ← try
      if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
    catch err =>
      IO.eprintln s!"Could not read plan. {err}"
      return 2
  match PlanFile.run input with
  | .error msg => IO.eprintln msg; return 2
  | .ok [] => IO.eprintln "Empty input"; return 2
  | .ok rows =>
    IO.println (toJson rows).compress
    return if rows.all (fun row => (row.getObjValAs? Bool "accepted").toOption == some true)
      then 0 else 1
