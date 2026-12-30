import FinalR
import Frontier.Export

open AtlasFrontier AtlasFrontier.FinalR TurmiteLean.Highways.Frontier

private def complete {b : Zone} {a z : Packed} {p m T : Nat} {flex : Bool}
    (e : Evidence b a z p m flex) (_ : Classified b TurmiteInterop.blank T p m flex)
    (win : Window) : IO Unit :=
  emit e T win

def main : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock,x,y,heading,west,south,width,height,mask,code,xmin,ymin,spanx,spany,copies,targets"
  complete Short.evidence Short.classified Short.window
  complete Long.evidence Long.classified Long.window
