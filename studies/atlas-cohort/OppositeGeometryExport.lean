import Opposite

open AtlasFrontier LastFailure

private def emit (word : String) (rows : List Profile) : IO Unit := do
  for g in rows do
    let b := g.box
    IO.println s!"{word},{b.west},{b.south},{b.width},{b.height},{g.lo},{g.stop}"

def main : IO Unit := do
  IO.println "rule,west,south,width,height,lo,stop"
  emit "LLLLLRRRLLL" Short18.LLLLLRRRLLL.plan
  emit "LLRLRRLLLLLLRL" Short18.LLRLRRLLLLLLRL.plan
  emit "LLLRLLRRLLLLRRR" Switch.plan
