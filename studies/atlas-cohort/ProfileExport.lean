import Frontier320.Profile

/-! The theorem "profile" identifies these values with the actual walks.
Every segment starts with an empty cache at time 256. -/
open AtlasFrontier.Short.Through320

def main : IO Unit := do
  IO.println "rule,first_move,last_move,tile_runs,tile_changes"
  for (r,k) in rows.zip proposed do
    let word := String.ofList (r.spelling.map fun rot => if rot == .left then 'L' else 'R')
    IO.println s!"{word},257,512,{k},{k-1}"
