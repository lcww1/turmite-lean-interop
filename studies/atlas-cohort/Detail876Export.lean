import Frontier876.Verified

open AtlasFrontier.Short.Through876

def spelling (r : AtlasFrontier.Record) :=
  String.ofList (r.spelling.map fun t => if t == .left then 'L' else 'R')

def main : IO Unit := do
  IO.println "rule,line_minimum,line_accepts,seed_origin,source_blocks,translated_blocks,turn_only,active_intervals,footprint_entries"
  for ((l,c),s) in (logs.zip comparisons).zip seeds do
    let w := spelling l.track.row
    let donor := if s.borrowed then spelling s.origin.row else ""
    IO.println s!"{w},{c.minimum},{c.accepts},{donor},{l.track.sources},{l.track.hits},{l.changed},{l.track.active},{l.sites}"
