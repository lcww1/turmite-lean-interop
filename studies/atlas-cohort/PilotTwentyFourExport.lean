import PilotTwentyFour

open TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier AtlasFrontier.PilotTwentyFour

/-- Export a prefix only if the record, endpoint and physical length have
a common segment proof. This is not a complete blank classification. -/
private def checked (r : Record) (n : Nat) (f : Replay.Frame) (s : Snapshot)
    (_ : Segment f (ant r.band) initial s n) (_ : n < r.clock) : Record × Nat :=
  (r,n)

def main : IO Unit := do
  let (r,n) := checked Bridge172.row 25165824 grid5 at25165824 replay (by decide)
  let word := String.ofList (r.spelling.map fun t => if t == .left then 'L' else 'R')
  IO.println "rule,clock,steps"
  IO.println s!"{word},{r.clock},{n}"
