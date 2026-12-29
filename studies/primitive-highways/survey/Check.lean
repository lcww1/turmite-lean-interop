module

import TurmiteInterop.RotationTest
meta import TurmiteInterop.RotationTest
open TurmiteInterop TurmiteInterop.Itinerary

/-! Re-evaluate the rotation criterion on each unquoted CSV result.
The visit counts here are empirical inputs from survey.py. -/
public def main : IO Unit := do
  let rows ← IO.FS.lines "survey/results.csv"
  unless rows.size == 4881 do throw (IO.userError "Unexpected row count")
  let mut flexible := 0
  let mut rigid := 0
  for row in rows.toList.drop 1 do
    let [word, _, prim, _, _, _, visits, _, outcome] := row.splitOn ","
      | throw (IO.userError row)
    let some m := visits.toNat? | throw (IO.userError row)
    let ts := word.toList.map fun c => if c == 'L' then Rotor.left else Rotor.right
    if h : ts = [] then throw (IO.userError row)
    else
      let result := rotationTest ⟨ts,h⟩ m
      unless outcome == (if result then "flexible" else "rigid") do
        throw (IO.userError row)
      if prim == "1" then
        if result then flexible := flexible+1 else rigid := rigid+1
  IO.println s!"Lean checked 4880 rotations. Primitive results {flexible} flexible, {rigid} rigid."
