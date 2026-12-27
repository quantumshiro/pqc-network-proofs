import Provision

/-! Finite replay for the four-site provisioning study. This executable
only packs and prints Boolean outputs of the proved check. -/
open Paper.Provision

private def feeds : Graph :=
  (List.range 4).flatMap fun x =>
    ((List.range 4).filter (· != x)).map fun y => (x,y)

private def graph (mask : Nat) : Graph :=
  feeds.zipIdx.filterMap fun (p,i) => if mask.testBit i then some p else none

private def senders (code : Nat) : Finset Nat :=
  (Finset.range 4).filter fun i => code.testBit i

private def results (F : Finset (Finset Nat)) (lost : Nat) :=
  (List.range 16).foldl (fun acc i =>
    if check F (senders i) lost then acc + 2^i else acc) (0 : Nat)

def main : IO Unit := do
  for mask in [:4096] do
    let F := obstructions (Finset.range 4) (graph mask)
    IO.println s!"{mask},{results F 0},{results F 1}"
