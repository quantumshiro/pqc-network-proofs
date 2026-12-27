import Windows

/-! Reproducible small cases for Paper.Windows. The executable computes
times by relaxation over order certificates. The Python oracle enumerates
actual tick assignments and independently tests delivery. -/
open NetworkPQC.Migration Paper.Windows Lean

namespace Replay

def vertices : Finset Nat := Finset.range 4

def inputs (mask : Nat) : List (Test Nat) := Id.run do
  let mut es := []
  let mut bit := 0
  for x in [:4] do
    for y in [:4] do
      if x != y then
        if mask.testBit bit then
          es := (⟨x,y,true,true,false,true⟩ : Test Nat) :: es
        bit := bit+1
  return es.reverse

structure Order where
  pos : Nat → Nat
  width : Nat

def orders : List Order := Id.run do
  let mut out := []
  for id in [:256] do
    let pos := fun x => id / 4^x % 4
    let size := fun y => (List.range 4).countP (fun v => pos v == y)
    let last := (List.range 4).foldl (fun acc v => max acc (pos v)) 0
    if (List.range (last+1)).all (fun i => size i > 0) then
      let width := (List.range 4).foldl (fun acc v => max acc (size v)) 0
      out := ⟨pos,width⟩ :: out
  return out.reverse

/-- At the fixed positive delay every feed requires strict precedence.
For a compatible order record the best deadline it certifies. -/
def best (os : List Order) (mask : Nat) : Except String (List Nat × Nat) := do
  let es := inputs mask
  let mut result := #[7,7,7,7]
  let mut seen := 0
  for o in os do
    if es.all (fun e => o.pos e.left < o.pos e.right) then
      seen := seen + 1
      let u := candidate es vertices (fun _ => 2) true (fun _ => 0) o.pos
      let h := vertices.sup u
      if h > 6 || !(checkOrder es vertices (fun _ => 2) true o.width (fun _ => 0) (fun _ => h) o.pos) ||
         !(checkSchedule es vertices (fun _ => 2) true o.width (fun _ => 0) (fun _ => h) u) then
        throw s!"certificate failed at graph {mask}, width {o.width}"
      for j in [o.width-1:4] do
        result := result.set! j (min h result[j]!)
  return (result.toList,seen)

def study (limit : Nat) : IO UInt32 := do
  let os := orders
  unless os.length == 75 do throw (IO.userError "expected 75 orders")
  for i in [:limit] do
    match best os i with
    | .error msg => throw (IO.userError msg)
    | .ok (ds,m) =>
      IO.println (String.intercalate "," ((i :: ds ++ [m]).map toString))
  return 0


/-- All one-feed tables on two sites, including self feeds and empty or
inverted change windows. Result order is mirrored in windows_study.py. -/
def small : IO UInt32 := do
  let U := Finset.range 2
  let windows := [(0,0), (0,2), (1,1), (1,2), (2,2), (2,1)]
  for x in [:2] do
    for y in [:2] do
      for m in [:16] do
        let e : Test Nat := ⟨x,y,m.testBit 0,m.testBit 1,m.testBit 2,m.testBit 3⟩
        let mut line := ""
        for a in windows do
          for b in windows do
            let r := fun i : Nat => if i = 0 then a.1 else b.1
            let due := fun i : Nat => if i = 0 then a.2 else b.2
            for d in [:3] do
              for k in [:3] do
                for expose in [false,true] do
                  let pass := feasible [e] U (fun _ => d) expose k r due
                  line := line.push (if pass then '1' else '0')
        IO.println line
  return 0

end Replay

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--small"] => Replay.small
  | [n] =>
    let some limit := n.toNat? | throw (IO.userError "number of graphs required")
    Replay.study limit
  | _ => throw (IO.userError "expected a graph count")
