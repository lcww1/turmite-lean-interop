import Grouped.Period22500Data
import Grouped.Period912Data

/-! Individual endpoint phases for the grouped count viewer. -/
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier.Grouped

def emit (rule : String) (grid : Replay.Frame) (a b : Snapshot) (zs : List Cell) : IO Unit :=
  for z in zs do
    IO.println s!"{rule},{z.1},{z.2},{read grid a.board z},{read grid b.board z}"

open LLLLRLLLRRLRRLLL in
def diagonal := emit "LLLLRLLLRRLRRLLL" grid at4386833 at4409333
  [(13,242),(31,260),(36,215),(72,251),(54,233),(48,227),(84,263)]

open LRLRLRRLLLRLRRRR in
def west := emit "LRLRLRRLLLRLRRRR" grid at4394004 at4394916
  [(-184,128),(-176,128),(-168,128),(-160,128),(-188,128),(-180,128),(-172,128),(-164,128)]

def main : IO Unit := do
  IO.println "rule,x,y,start,finish"
  diagonal
  west
