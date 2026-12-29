import Frontier1124.Verified

open AtlasFrontier.Short.Through1124

def main (args : List String) : IO Unit := do
  IO.println "rule,earlier,later,dx,dy,sites,different"
  for l in (if args == ["--sample"] then timed else [longer]) do
    let w := String.ofList (l.rule.turns.map fun t => if t == .left then 'L' else 'R')
    for h in l.edges do
      IO.println s!"{w},{h.earlier},{h.later},{h.delta.1},{h.delta.2},{h.sites},{h.different}"
