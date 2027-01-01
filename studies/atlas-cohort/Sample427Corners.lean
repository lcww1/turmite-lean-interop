import Sample427.Link
open AtlasFrontier.Sample427.Corners AtlasFrontier.Short3500.LLRLRRLLLRLRR

def main : IO Unit := do
  for i in [0:1031] do
    let ms := List.range' (ceiling i+1) (count i)
    if ms.length ≥ 2 then
      let cell := if ms.length = 2 then s!"{(corner i).1}:{(corner i).2}" else ""
      IO.println s!"{i},{String.intercalate " " (ms.map toString)},{cell}"
