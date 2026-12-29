import Frontier1296.Verified

open AtlasFrontier.Short.Through1296

def spelling (r : AtlasFrontier.Record) :=
  String.ofList (r.spelling.map fun t => if t == .left then 'L' else 'R')

def main : IO Unit := do
  IO.println "rule,line_minimum,line_accepts,seed_origin"
  for (c,s) in comparisons.zip seeds do
    let w := spelling c.row
    let donor := if s.borrowed then spelling s.origin.row else ""
    IO.println s!"{w},{c.minimum},{c.accepts},{donor}"
