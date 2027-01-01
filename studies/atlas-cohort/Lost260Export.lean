import Lost260
open AtlasFrontier.LastFailure.Lost260

def main : IO Unit := do
  for m in [1:36] do
    IO.println s!"first,{m},{initialWait m}"
    for (a,b) in pauses m do IO.println s!"gap,{m},{a},{b}"
  for z in marks do IO.println s!"mark,{z.1},{z.2}"
  for z in inner do IO.println s!"inner,{z.1},{z.2}"
  for i in [959:1219] do
    for z in westList i do IO.println s!"equal,{i},{z.1},{z.2},{reject i}"
    for z in eastList i do IO.println s!"outside,{i},{z.1},{z.2},{reject i}"
  for i in times do
    let status := if Already i then "empty" else if Window i then "lost" else "same"
    IO.println s!"overlap,{i},{status},{String.intercalate " " ((live i).map toString)}"
