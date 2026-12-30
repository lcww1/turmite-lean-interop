import Short16.Rigid
open AtlasFrontier.Short16.LRRLRLRLLLRLRLR

def main : IO Unit := do
  let c := claim
  let w := c.spelling
  let v := c.drift
  IO.println ("rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock," ++
    "position,pose,rectangle,delay,box_runs,run_bound")
  IO.println (s!"{w},{w},1,{c.lag},{v.1},{v.2},{c.visits},,rigid,{c.obs}," ++
    s!"{c.pos},{c.pos+1},{c.atBox},{c.delay},{c.boxes},{c.cap}")
