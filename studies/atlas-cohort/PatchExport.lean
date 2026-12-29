import Frontier420.Profile

open AtlasFrontier.Short.Through420

def main : IO Unit := do
  IO.println "rule,clock,changed_tiles,occupied_tiles"
  for p in extended do
    let word := String.ofList (p.seed.row.spelling.map fun r => if r == .left then 'L' else 'R')
    for ((a,b),i) in (counts p).zipIdx do
      IO.println s!"{word},{512+i*256},{a},{b}"
