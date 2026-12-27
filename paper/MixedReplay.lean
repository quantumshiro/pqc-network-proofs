import Intervals

/-! Compare bounds using heterogeneous lags. A ternary digit means no
feed, one tick, or two ticks. For four sites also vary every release
independently over the first two indices. -/
open Paper.Intervals NetworkPQC.Migration

def requests (n code : Nat) : List (Test Nat) × List (Nat × Nat) := Id.run do
  let mut v := code
  let mut feeds := []
  let mut short := []
  for x in [:n] do
    for y in [x+1:n] do
      if v%3 != 0 then
        feeds := (⟨x,y,true,true,false,true⟩ : Test Nat) :: feeds
        if v%3 = 1 then short := (x,y) :: short
      v := v/3
  return (feeds.reverse,short)

def main : IO Unit := do
  for n in [4:6] do
    let ids := List.range n
    for mask in [:(if n = 4 then 16 else 1)] do
      let release := fun x => if mask.testBit x then 1 else 0
      for code in [:(3 ^ (n*(n-1)/2))] do
        let (feeds,short) := requests n code
        let delay := fun e : Test Nat => if short.contains (e.left,e.right) then 1 else 2
        let row := ids.map fun k =>
          let report := inspect feeds ids delay true (k+1) release id
          (report.grouped,report.lower (k+1))
        let values := row.map Prod.fst ++ row.map Prod.snd
        IO.println (String.intercalate "," ((n :: mask :: code :: values).map toString))
