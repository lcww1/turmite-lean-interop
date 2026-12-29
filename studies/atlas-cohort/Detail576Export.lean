import Frontier576.Audit
import Frontier576.Payload

open AtlasFrontier.Short.Through576 TurmiteInterop.CheckpointReplay

def main : IO Unit := do
  IO.println "rule,line_minimum,line_accepts,changed_tiles,occupied_tiles,layout,supplied,patches"
  for (x,c) in extended.zip comparisons do
    let w := String.ofList (c.row.spelling.map fun r => if r == .left then 'L' else 'R')
    let (costs,bits) := measure x
    let changed := String.intercalate "|" (costs.map (fun p => toString p.1))
    let occupied := String.intercalate "|" (costs.map (fun p => toString p.2))
    let mask := String.ofList (bits.map fun b => if b then 'F' else 'P')
    IO.println s!"{w},{c.minimum},{c.accepts},{changed},{occupied},{mask},{supplied x.parts},{patches bits}"
