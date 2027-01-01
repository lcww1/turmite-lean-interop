import Sample418.Link
open AtlasFrontier.Sample418.Corners AtlasFrontier.Short3000.LLRLRRLRLLLRR

def main : IO Unit := do
  for i in [0:2410] do
    let ms := List.range' (ceiling i+1) (count i)
    if ms.length ≥ 2 then
      let cell := if ms.length = 3 then s!"{(corner i).1}:{(corner i).2}" else ""
      IO.println s!"{i},{String.intercalate " " (ms.map toString)},{cell}"
