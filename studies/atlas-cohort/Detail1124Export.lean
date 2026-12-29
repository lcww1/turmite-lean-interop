import Frontier1124.Verified

open AtlasFrontier.Short.Through1124

def spelling (r : AtlasFrontier.Record) :=
  String.ofList (r.spelling.map fun t => if t == .left then 'L' else 'R')

def main : IO Unit := do
  IO.println "rule,line_minimum,line_accepts,seed_origin,source_blocks,translated_blocks,turn_only,active_intervals,footprint_entries"
  for (c,s) in comparisons.zip seeds do
    let w := spelling c.row
    let donor := if s.borrowed then spelling s.origin.row else ""
    let figures := if w = String.ofList (longer.rule.turns.map fun t => if t == .left then 'L' else 'R') then
        s!"{longer.sources},{longer.uses},{longer.changed},{longer.active},{longer.sites}"
      else "0,0,0,0,0"
    IO.println s!"{w},{c.minimum},{c.accepts},{donor},{figures}"
