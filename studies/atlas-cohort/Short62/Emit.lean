import Short62.Census
namespace AtlasFrontier.Short62
set_option autoImplicit false

def emit (rows : List Record) : IO Unit := do
  IO.println ("rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock," ++
    "position,pose,rectangle,delay,box_runs,run_bound,previous_x,previous_y," ++
    "heading,along,west,south,width,height,contains_previous")
  for r in rows do
    let c := r.c
    let w := c.spelling
    let v := c.drift
    let heading := match r.face with
    | .north => "N" | .east => "E" | .south => "S" | .west => "W"
    let a := r.box
    IO.println (s!"{w},{w},1,{c.lag},{v.1},{v.2},{c.visits},{c.alt},flexible,{c.obs}," ++
      s!"{c.pos},{c.pos+1},{c.atBox},{c.delay},{c.boxes},{c.cap},{r.prev.1},{r.prev.2}," ++
      s!"{heading},{r.component},{a.west},{a.south},{a.width},{a.height},{r.contains}")

end AtlasFrontier.Short62
