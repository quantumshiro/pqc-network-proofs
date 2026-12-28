import ScaleTargets

/-! Read off both sides of each minimum certified in ScaleTargets. -/

open Paper.Scale Paper.Strata

def main : IO Unit := do
  for s in [Size.survey, Size.large] do
    let n := s.width
    for (groups, g) in [("product", Grouping.independent), ("all", .arbitrary)] do
      for (loss, b) in [("product", Basis.product), ("all", .all)] do
        for (menu, c) in [("either", Menu.either), ("first", .first), ("both", .both)] do
          for (plan, p) in [("G", Plan.lead), ("GH", .alternate), ("H", .trail)] do
            let t := minimum s g b c p
            let val := g.num c p n
            IO.println (s!"{s.total},{s.fixed},{n},{groups},{loss},{menu},{plan},{t}," ++
              s!"{p.k n t},{p.l n t},{val (t-1)},{val t},{g.den n}")
