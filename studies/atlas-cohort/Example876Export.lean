import Frontier876.Example

/-! All three finite traces are computed directly on the blank grid. -/
open TurmiteInterop AtlasFrontier
open TurmiteLean.Highways.Frontier.LLLLLLLLLLLLRLRR

def main : IO Unit := do
  let w := ant band
  IO.println "start,offset,x,y,heading,phase,turn"
  for base in [336,448,496] do
    for i in [:17] do
      let s := walk w blank (base+i)
      let heading := match s.heading with
        | .north => "N" | .east => "E" | .south => "S" | .west => "W"
      let read := if i == 16 then "," else
        toString s.read ++ (if letter w s.read == .left then ",L" else ",R")
      IO.println s!"{base},{i},{s.cell.1},{s.cell.2},{heading},{read}"
