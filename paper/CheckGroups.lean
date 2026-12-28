import GroupSurvey
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

/-!
# Exact probabilities with unlisted off-path signers

The JSON parser is a convenience layer. CompactSampling evaluates the
placements and QuotaSearch inverts a placement target. The outage model
of ScaleAvailability does not enter this calculation.
-/

open Lean Paper.GroupSurvey

namespace GroupsFile

structure Pool where
  size : Nat
  take : Nat
  onPaths : List Nat
  deriving FromJson

structure Request where
  name : String
  groupG : Pool
  groupH : Pool
  confirmed : List Nat
  unavailable : List Nat
  losses : Nat
  demands : List (List (List Nat))
  goalBasisPoints : Nat
  patternBudget : Option Nat
  deriving FromJson

def Pool.check (a : Pool) (label : String) : Except String Unit := do
  if a.take > a.size then throw s!"{label}.take exceeds group size"
  if a.onPaths.length > a.size then throw s!"{label}.onPaths exceeds group size"

def fields (doc : Json) (keys : List String) : Except String Unit := do
  let obj ← doc.getObj?
  for (key, _) in obj.toList do
    unless key ∈ keys do throw s!"Unexpected field {key}"

def parse (doc : Json) : Except String Request := do
  fields doc ["name","groupG","groupH","confirmed","unavailable","losses","demands",
    "goalBasisPoints","patternBudget"]
  for group in ["groupG","groupH"] do
    fields (← doc.getObjVal? group) ["size","take","onPaths"]
  let a : Request ← fromJson? doc
  a.groupG.check "groupG"
  a.groupH.check "groupH"
  if a.goalBasisPoints > 10000 then throw "goalBasisPoints must be in 0..10000"
  if a.demands.isEmpty then throw "Expected at least one demand"
  if a.demands.flatten.any List.isEmpty then throw "A candidate must list its required signers"
  let ids := a.confirmed ++ a.unavailable ++ a.groupG.onPaths ++ a.groupH.onPaths
  unless ids.toFinset.card = ids.length do throw "Repeated or overlapping signer IDs"
  unless ids.toFinset = a.demands.flatten.flatten.toFinset do
    throw "Classify every candidate ID exactly once. Omit all off-path IDs"
  let relevant := a.groupG.onPaths.length + a.groupH.onPaths.length
  let budget := a.patternBudget.getD 65536
  if budget = 0 ∨ relevant > budget.log2 then
    throw s!"2^{relevant} patterns exceed patternBudget. Reduce on-path IDs or raise this limit"
  return a

def examine (doc : Json) : Except String Json := do
  let a ← parse doc
  let G := a.groupG
  let H := a.groupH
  let model : Inventory := ⟨G.size,H.size,G.onPaths.toFinset,H.onPaths.toFinset,
    a.confirmed.toFinset,a.losses,a.demands⟩
  unless model.Valid do throw "Invalid group inventory"
  let r := model.rate G.take H.take
  let goal : ℚ := a.goalBasisPoints / (10000 : ℚ)
  let first := fun p => toJson ((model.first p goal).map toString)
  return Json.mkObj [
    ("name",toJson a.name),
    ("patterns",toJson (toString (2^(G.onPaths.length + H.onPaths.length) : Nat))),
    ("numerator",toJson (toString r.num)), ("denominator",toJson (toString r.den)),
    ("goalBasisPoints",toJson a.goalBasisPoints),
    ("reached",toJson (decide (goal ≤ r))),
    ("minimum",Json.mkObj [("G",first .lead),("GH",first .alternate),("H",first .trail)])]

def run (input : String) : Except String (List Json) := do
  let doc ← Json.parse input
  if let .arr cases := doc then
    if cases.isEmpty then throw "Expected at least one case"
    return ← cases.toList.mapIdxM fun i row =>
      (examine row).mapError (fun msg => s!"Case {i+1}. {msg}")
  return [← examine doc]

end GroupsFile

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "Expected one JSON file or - for stdin"; return 2
  let input ← try
      if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
    catch err =>
      IO.eprintln s!"Could not read groups. {err}"
      return 2
  match GroupsFile.run input with
  | .error msg => IO.eprintln msg; return 2
  | .ok rows => IO.println (toJson rows).compress; return 0
