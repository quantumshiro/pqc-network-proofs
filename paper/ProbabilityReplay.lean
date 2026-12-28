import ProbabilityExample

/-! Replay the product enumeration, preserving the unreduced integer weights. -/

open Paper.ProbabilityExample

def main : IO Unit := do
  for (order, w) in [("uniform", Law.uniform), ("weighted", Law.weighted)] do
    for (outage, q) in [("independent", independent), ("shared", shared)] do
      for m in [:5] do
        IO.println (s!"{order},{outage},{m},{passingWeight w m},{allWeight w}," ++
          s!"{availableWeight w q m},{jointWeight w q}")
