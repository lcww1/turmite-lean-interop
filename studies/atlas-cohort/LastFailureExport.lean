import LastFailure
open AtlasFrontier AtlasFrontier.LastFailure.LLRL

private def emit (b : TurmiteLean.Highways.Frontier.Zone) (T p : Nat)
    (_ : Classified b TurmiteInterop.blank T p 1 true)
    (_ : Translation.Join b.word b.drift p (T-1))
    (_ : AtlasCohort.primitive b.word.turns = true)
    (_ : TurmiteInterop.Itinerary.Agrees (ant b) 1 1) : IO Unit := do
  let w := String.ofList (b.word.turns.map fun r => if r == .left then 'L' else 'R')
  IO.println s!"{w},{w},1,{p},{b.drift.1},{b.drift.2},1,1,flexible,{T}"

def main : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock"
  emit band 256241 384 classified clock primitive alternative
