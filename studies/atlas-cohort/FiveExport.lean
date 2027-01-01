import Five.Rows
open AtlasFrontier.Five

def main : IO Unit := do
  for m in [1:32] do
    IO.println s!"first,{m},{initialWait m}"
    for (a,b) in pauses m do IO.println s!"gap,{m},{a},{b}"
  for z in marks do IO.println s!"mark,{z.1},{z.2}"
  for i in [3016:3048] do
    for m in live i do
      let x := east i
      IO.println s!"peak,{i},{m},{x},{digit x m 0},{digit x m 1},{digit x m 2}"
      for j in [0:2] do
        for z in clashes x m j do
          let u := AtlasFrontier.LastFailure.back (TurmiteInterop.Itinerary.scale axis.d m) j z
          IO.println s!"hit,{i},{m},{j},{z.1},{z.2},{readAt m j u},{readAt m (j+1) u}"
