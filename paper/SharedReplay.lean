import SharedChecks

/-! Emit the common-input comparison. Integer powers and a common
denominator preserve the last rounding digit at large service counts. -/

open Paper.ProtocolLaws Paper.Shared

private def pct6 (a b : Nat) : Nat := (2*100000000*a+b)/(2*b)
private def pct (x : ℚ) := pct6 x.num.toNat x.den

private def emit (name : String) (r : ℚ) (p : Bool → ℚ) : IO Unit := do
  let m := marginal r p
  let h := r.den
  let x := r.num.toNat
  let n := Nat.lcm (p false).den (p true).den
  let a := (p false).num.toNat * (n / (p false).den)
  let b := (p true).num.toNat * (n / (p true).den)
  for d in [1,2,10,24,25,1000,111111] do
    let c := pct6 (m.num.toNat ^ d) (m.den ^ d)
    let s := pct6 ((h-x)*a^d+x*b^d) (h*n^d)
    IO.println (s!"{name},{d},{pct r},{pct (p false)},{pct (p true)},{pct m}," ++
      s!"{c},{s},{pct (least r d p)},{pct m}")

def main : IO Unit := do
  emit "BGPsec" (transit.prob id) (fun x => Paper.ParallelServices.Example.outages.prob
    (Paper.Transit.success x))
  for (name, e) in [("DNSSEC", Event.dnssec), ("TLS", .tls13), ("QUIC", .quic1),
      ("IKEv2", .ikev2), ("SSH", .ssh), ("SSH-reserve", .reserve)] do
    emit name (left.prob id) (rate e)
