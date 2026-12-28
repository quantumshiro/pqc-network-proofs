import ProtocolLaws

/-! Compute the four protocol verdicts and the certified percentage row. -/

open Paper.ProtocolLaws

private def verdict (b : Bool) : Nat := if b then 1 else 0

def main : IO Unit := do
  for (name, e) in [("DNSSEC", Event.dnssec), ("TLS", .tls13), ("QUIC", .quic1),
      ("IKEv2", .ikev2), ("SSH", .ssh), ("SSH-reserve", .reserve)] do
    let T := e.test
    let (lo,mid,hi) := e.row
    IO.println (s!"{name},{verdict (T false false)},{verdict (T false true)}," ++
      s!"{verdict (T true false)},{verdict (T true true)},80,75,{lo},{mid},{hi}")
