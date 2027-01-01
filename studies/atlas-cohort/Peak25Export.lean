import Peak25
open AtlasFrontier.LastFailure.Peak25

def main : IO Unit := do
  for m in [1:88] do
    IO.println s!"first,{m},{initialWait m}"
    for (a,b) in pauses m do IO.println s!"gap,{m},{a},{b}"
  for z in marks do IO.println s!"mark,{z.1},{z.2}"
  for z in inner do IO.println s!"inner,{z.1},{z.2}"
  for i in [0:7545] do
    if (live i).length == 25 then
      IO.println s!"start,{i},{tip i |>.1},{tip i |>.2}"
      for z in common i do IO.println s!"site,{i},{z.1},{z.2}"
