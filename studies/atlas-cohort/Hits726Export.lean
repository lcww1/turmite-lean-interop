import LocalStudy.Index

open AtlasFrontier.Short.Through726

def main : IO Unit := do
  IO.println "rule,earlier,later,dx,dy,sites"
  for l in logs do
    let w := String.ofList (l.track.row.spelling.map fun t => if t == .left then 'L' else 'R')
    for h in l.blocks do
      IO.println s!"{w},{h.earlier},{h.later},{h.delta.1},{h.delta.2},{h.count}"
