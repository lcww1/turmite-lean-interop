import Control100

open TurmiteInterop TurmiteInterop.Itinerary
open AtlasFrontier AtlasFrontier.Short.Control100

/-- Tie the exported row at index 238 to its completed blank classification
and to a concrete clear cut for the full-history visit count. -/
private def checked
    (_ : schedule[238]? = some longWalk)
    (_ : longWalk.steps = longWalk.row.clock)
    (_ : Classified longWalk.row.band blank longWalk.row.clock
      longWalk.row.period longWalk.row.minimum longWalk.row.flex)
    (_ : ∃ h : Plan (ant longWalk.row.band) blank,
      h.N = longWalk.steps ∧ h.p = longWalk.row.period ∧ h.v = longWalk.row.band.drift ∧
      ∀ K, 102377343 ≤ K → h.Clear K ∧ h.MinimumVisits K longWalk.row.minimum) :=
  schedule

def main : IO Unit := do
  IO.println "rule,clock,steps"
  for p in checked bridge_length.1 bridge_length.2.2.2.1 completed Mega100.visits do
    let word := String.ofList (p.row.spelling.map fun r => if r == .left then 'L' else 'R')
    IO.println s!"{word},{p.row.clock},{p.steps}"
