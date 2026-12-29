import Frontier726.Audit

open AtlasFrontier.Short.Through726

def spelling (r : AtlasFrontier.Record) :=
  String.ofList (r.spelling.map fun t => if t == .left then 'L' else 'R')

def main : IO Unit := do
  IO.println "rule,line_minimum,line_accepts,seed_origin,translated_blocks,footprint_entries"
  for (x,c) in extended.zip comparisons do
    let w := spelling x.seed.row
    let donor := if x.seed.borrowed then spelling x.seed.origin.row else ""
    IO.println s!"{w},{c.minimum},{c.accepts},{donor},{x.track.hits},{x.track.footprint}"
