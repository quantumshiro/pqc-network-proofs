import ServiceShare

/-! Report percentages in millionths of one percent. Round half up.
The target comparison uses full precision, including at d=25,26. -/

open Paper.ParallelServices.Example

private def pct6 (a b : Nat) : Nat := (2*100000000*a + b)/(2*b)

def main : IO Unit := do
  let p := outages.prob success
  let n := p.num.toNat
  let b := p.den
  for d in [1,25,26,100,500,1000,2000,2500,3000,4000,5000,6000,7000,
            7500,8000,9000,10000,15000,20000,25000,50000,100000,111111] do
    let l := b - d * (b-n)
    let top := n^d
    let bot := b^d
    let product := pct6 top bot
    let g := 9975
    let j := Paper.ServiceShare.allowance d (999/1000)
    let low := (j+1)*b
    let high := (d-j)*b
    IO.println (s!"{d},{signers.card*d},{Paper.Strata.Menu.both.demands.length*d}," ++
      s!"{pct6 l b},{product},{pct6 n b}," ++
      s!"{if 10000*top ≥ g*bot then 1 else 0},{if 10000*l ≥ g*b then 1 else 0}," ++
      s!"{j},{pct6 (low-d*(b-n)) low},{pct6 (min high (d*n)) high}")
