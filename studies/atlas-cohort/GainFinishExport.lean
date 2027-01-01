import GainFinish
open AtlasFrontier AtlasFrontier.Short62

private def emit (c : Claim) (_checked : Proved c) : IO Unit := do
  IO.println ("rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock," ++
    "position,pose,rectangle,delay")
  let w := c.spelling
  let v := c.drift
  IO.println (s!"{w},{w},1,{c.lag},{v.1},{v.2},{c.visits},{c.alt},flexible,{c.obs}," ++
    s!"{c.pos},{c.pos+1},{c.atBox},{c.delay}")

def main : IO Unit := emit GainOnly.claim GainFinish.verified
