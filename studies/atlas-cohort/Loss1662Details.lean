import Loss1662
open AtlasFrontier.LastFailure.Loss1662

/-- Physical sites, entrance readings and exact reach test for the loss viewer.
The row at 67 stands for the tail. Coordinates of the partner still depend on m. -/
def main : IO Unit := do
  IO.println "lo,x,y,m,base,partner,inside,hit"
  for s in book do
    if s.loss then
      for z in s.shared do
        for m in s.waits do
          if !(known z && known (move m z)) then throw (IO.userError "unknown phase")
          let inside := decide (s.L ≤ z.1 ∧ s.floor z.1 m ≤ z.2)
          IO.println (String.intercalate "," [toString s.lo,toString z.1,toString z.2,toString m,
            toString (value z),toString (value (move m z)),toString inside,toString (s.test z m)])
