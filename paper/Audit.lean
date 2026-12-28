import Lean
import Checks
import Availability
import Barriers

/-! Check every declaration owned by the thirteen proof supplements, including
private definitions and generated lemmas. Only the standard Lean foundations
are permitted. The CLI, test drivers and this inspection code are separate. -/

open Lean in
run_elab do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := [`Checks, `Policy, `Windows, `Bridge, `Provision, `Comparisons,
    `Probability, `ProbabilityExample, `Coupling, `Availability, `Bounds, `Intervals, `Barriers]
  let mut total := 0
  let mut thms := 0
  let mut found : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod do continue
    found := found.insert mod
    total := total + 1
    if info.isTheorem then thms := thms + 1
    for dep in (← collectAxioms name) do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {name} ({mod})"
  for mod in modules do
    unless found.contains mod do throwError "Missing supplement {mod}"
  if thms == 0 then throwError "No theorems found"
  IO.println s!"Supplement audit passed. {modules.length} modules, {total} declarations, {thms} theorem declarations."
