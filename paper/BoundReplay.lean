import Bounds

/-! Reproduce the lower bound on all topologically numbered graphs
with four to six vertices. Inputs are synthetic. The hint is the identity
permutation, which visits every sender before each of its receivers. -/
open Paper.Bounds NetworkPQC.Migration

def inputs (n mask : Nat) : List (Test Nat) := Id.run do
  let mut es := []
  let mut bit := 0
  for i in [:n] do
    for j in [i+1:n] do
      if mask.testBit bit then
        es := (⟨i,j,true,true,false,true⟩ : Test Nat) :: es
      bit := bit+1
  return es.reverse

def main : IO Unit := do
  for n in [4:7] do
    let ids := List.range n
    for mask in [:(2 ^ (n*(n-1)/2))] do
      let es := inputs n mask
      let row := ids.map fun k =>
        completionBound es ids (fun _ => 2) true (k+1) (fun _ => 0) id
      IO.println (String.intercalate "," ((n :: mask :: row).map toString))
