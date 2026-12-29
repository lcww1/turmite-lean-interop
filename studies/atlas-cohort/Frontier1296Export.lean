import Frontier.Export
import Frontier1296.Windows

open AtlasFrontier

def main : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock,x,y,heading,west,south,width,height,mask,code,xmin,ymin,spanx,spany,copies,targets"
  for (r,win) in AtlasFrontier.Short.Through1296.reports do
    emit r.proof r.clock win
