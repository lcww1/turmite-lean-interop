import Ten.Failures
open AtlasFrontier.Ten

def main : IO Unit := do
  for m in [1:26] do
    IO.println s!"first,{m},{initialWait m}"
    for (a,b) in pauses m do IO.println s!"gap,{m},{a},{b}"
  for z in marks do IO.println s!"mark,{z.1},{z.2}"
  for i in [0:3096] do
    if noSingleCell i then IO.println s!"absent,{i}"
  for s in census do
    let c := box s.lo
    IO.println s!"span,{s.lo},{s.stop},{c.1},{c.2}"
    for z in s.data.common do IO.println s!"share,{s.lo},{z.1},{z.2}"
    for m in s.ms do
      for (j,z,l,r) in digits c m do
        IO.println s!"hit,{s.lo},{s.stop},{m},{j},{z.1},{z.2},{l},{r}"
