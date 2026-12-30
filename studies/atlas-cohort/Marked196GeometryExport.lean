import Marked196

open AtlasFrontier.Short30.LLLLLRLLLRLRLLR

/-- Geometric inputs for the finite illustration. In the edge rows, x and
y are the west and south boundaries of the tight one-period box. -/
def main : IO Unit := do
  IO.println "kind,x,y,width,height,from_offset,until_offset"
  for g in plan do
    let b := g.box
    IO.println s!"edges,{b.west},{b.south},{b.width},{b.height},{g.lo},{g.stop}"
  for z in marks do
    IO.println s!"mark,{z.1},{z.2},,,,"
