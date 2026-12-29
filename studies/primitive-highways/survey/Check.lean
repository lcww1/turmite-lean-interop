module

import TurmiteInterop.RotationTest
meta import TurmiteInterop.RotationTest
open TurmiteInterop TurmiteInterop.Itinerary

/-! Re-evaluate the rotation criterion on each unquoted CSV result.
Visit counts are empirical inputs from survey.py. Rotating by a positive
offset below the length and matching the whole word detects a proper power. -/
public def main : IO Unit := do
  let rows ← IO.FS.lines "survey/results.csv"
  unless rows.size == 4881 &&
      rows[0]? == some "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome" do
    throw (IO.userError "Unexpected Atlas header or row count")
  let mut flexible := 0
  let mut rigid := 0
  for row in rows.toList.drop 1 do
    let [word, _, prim, _, _, _, visits, alt, outcome] := row.splitOn ","
      | throw (IO.userError row)
    let some m := visits.toNat? | throw (IO.userError row)
    unless m > 0 && word.toList.all (fun c => c == 'L' || c == 'R') do
      throw (IO.userError row)
    let ts := word.toList.map fun c => if c == 'L' then Rotor.left else Rotor.right
    if h : ts = [] then throw (IO.userError row)
    else
      let w : Word := ⟨ts,h⟩
      let result := rotationTest w m
      let primitive := !rotationTest w ts.length
      let first := (List.range ts.length).find? fun a => a > 0 &&
        (List.range m).all fun j =>
          decide (letter w ((a+j) % ts.length) = letter w (j % ts.length))
      unless prim == (if primitive then "1" else "0") &&
          alt == (first.map toString).getD "" &&
          outcome == (if result then "flexible" else "rigid") do
        throw (IO.userError row)
      if primitive then
        if result then flexible := flexible+1 else rigid := rigid+1
  unless flexible == 4810 && rigid == 33 do throw (IO.userError "Unexpected primitive totals")
  IO.println s!"Lean checked 4880 rows. Primitive results {flexible} flexible, {rigid} rigid."
