import SingleRight
open AtlasFrontier AtlasFrontier.SingleRight

/-- Emit the two previously uncovered literal rows only. The threshold
is the first repeat of the whole reading on the *blank* walk. -/
private def emit (k : Nat) (_ : Clocks (rule k) k id)
    (_ : Classified (band k) TurmiteInterop.blank (eventStart k) (period k) (k-1) true)
    (_ : AtlasCohort.primitive (rule k).turns = true)
    (_ : TurmiteInterop.Itinerary.Agrees (ant (band k)) (k-1) 1) : IO Unit := do
  let w := String.ofList ((rule k).turns.map fun r => if r == .left then 'L' else 'R')
  IO.println s!"{w},{w},1,{period k},{delta.1},{delta.2},{k-1},1,flexible,{eventStart k}"

def main : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock"
  emit 10 (clocks 10 (by decide)) (classified 10 (by decide)) (primitive 10)
    ((alternative 7 1 (by decide) (by decide)).mpr rfl)
  emit 11 (clocks 11 (by decide)) (classified 11 (by decide)) (primitive 11)
    ((alternative 8 1 (by decide) (by decide)).mpr rfl)
