import Pair259
import Frontier.Export

open AtlasFrontier AtlasFrontier.Verified TurmiteLean.Highways.Frontier

private def complete {b : Zone} {a z : Packed} {p m T : Nat} {flex : Bool}
    (e : Evidence b a z p m flex) (_ : Classified b TurmiteInterop.blank T p m flex)
    (win : Window) : IO Unit :=
  emit e T win

def main : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock,x,y,heading,west,south,width,height,mask,code,xmin,ymin,spanx,spany,copies,targets"
  complete LLLLLLRRRRR.evidence LLLLLLRRRRR.classified LLLLLLRRRRR.window
  complete LLLLLLRLRLR.evidence LLLLLLRLRLR.classified LLLLLLRLRLR.window
