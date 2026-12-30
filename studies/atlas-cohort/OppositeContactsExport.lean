import Opposite

open AtlasFrontier LastFailure
open TurmiteLean.Highways.Frontier

/-- The lower left and dimensions of the exact patch follow the tip digit. -/
private def emit (word tip : String) (rows : List Diagonal.Contact)
    (patch : Diagonal.Contact → Panel) : IO Unit := do
  for r in rows do
    let b := patch r
    IO.println s!"{word},{r.m},{r.lo},{r.stop},{r.cell.1},{r.cell.2},{r.phase},{tip},{b.west},{b.south},{b.width},{b.height}"

private def point (r : Diagonal.Contact) : Panel := ⟨r.cell.1,r.cell.2,1,1⟩

def main : IO Unit := do
  IO.println "rule,m,lo,stop,x,y,phase,tip,west,south,width,height"
  emit "LLLLLRRRLLL" "NE" Short18.LLLLLRRRLLL.contacts point
  emit "LLRLRRLLLLLLRL" "SW" Short18.LLRLRRLLLLLLRL.contacts point
  emit "LLLRLLRRLLLLRRR" "NE" Switch.ne Switch.patch
  emit "LLLRLLRRLLLLRRR" "SW" Switch.sw Switch.patch
