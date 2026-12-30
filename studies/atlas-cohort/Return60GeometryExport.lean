import GapReturn60.Corners

open AtlasFrontier.GapReturn60.LLLLLLRRLRRR

/-- Geometric inputs for the finite illustration. In the edge rows, x and
y are the west and south boundaries of the tight one-period box. -/
def main : IO Unit := do
  IO.println "kind,x,y,width,height,from_offset,until_offset,multiplier"
  for g in plan do
    let b := g.box
    IO.println s!"edges,{b.west},{b.south},{b.width},{b.height},{g.lo},{g.stop},"
  for z in marks do
    let onset := 98 * index z + 31
    IO.println s!"mark,{z.1},{z.2},,,{onset},{onset+42},{multiplier z}"
