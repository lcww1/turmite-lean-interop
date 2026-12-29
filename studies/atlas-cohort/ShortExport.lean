import Frontier.Export
import ShortFrontier.Windows
import Segmented

open AtlasFrontier AtlasFrontier.Verified TurmiteLean.Highways.Frontier

/-- The clock of a completed example is taken from its classification theorem. -/
def complete {b : Zone} {a z : Packed} {p m T : Nat} {flex : Bool}
    (e : Evidence b a z p m flex) (_ : Classified b TurmiteInterop.blank T p m flex)
    (win : Window) : IO Unit :=
  emit e T win

def main (args : List String) : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock,x,y,heading,west,south,width,height,mask,code,xmin,ymin,spanx,spany,copies,targets"
  if args == ["--complete"] then
    complete LR.evidence LR.classified LR.window
    complete LLLLLLRRLRL.evidence LLLLLLRRLRL.classified LLLLLLRRLRL.window
  else
    for (r,win) in AtlasFrontier.Short.reports do
      emit r.proof r.clock win
