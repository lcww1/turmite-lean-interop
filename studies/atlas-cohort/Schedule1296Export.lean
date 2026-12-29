import Frontier1296.Schedule

def main : IO Unit := do
  IO.println "rule,clock,steps"
  for p in AtlasFrontier.Short.Through1296.schedule do
    let word := String.ofList (p.row.spelling.map fun r => if r == .left then 'L' else 'R')
    IO.println s!"{word},{p.row.clock},{p.steps}"
