import Frontier35252.Seeds
import Frontier35252.Comparisons
import Frontier1662.Residue

open AtlasFrontier.Short.Through35252
open AtlasFrontier.Short.Through1662 (shifts phaseLimit)

def spelling (r : AtlasFrontier.Record) :=
  String.ofList (r.spelling.map fun t => if t == .left then 'L' else 'R')

def main : IO Unit := do
  IO.println "rule,line_minimum,line_accepts,seed_origin,phase_limits"
  for (c,s) in comparisons.zip seeds do
    let w := spelling c.row
    let donor := if s.borrowed then spelling s.origin.row else ""
    let word := AtlasFrontier.ant c.row.band
    let ks := String.intercalate "|" ((shifts word).map (fun a => toString (phaseLimit word a)))
    IO.println s!"{w},{c.minimum},{c.accepts},{donor},{ks}"
