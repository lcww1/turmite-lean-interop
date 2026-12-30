import Marked196

/-- Coordinates refer to the physical plane, with north positive. -/
def main : IO Unit := do
  IO.println "multiplier,offset,stop,x,y,phase"
  for r in AtlasFrontier.Short30.LLLLLRLLLRLRLLR.contacts do
    IO.println s!"{r.m},{r.lo},{r.stop},{r.cell.1},{r.cell.2},{r.phase}"
