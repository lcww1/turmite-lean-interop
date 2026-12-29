import Cohort.Semantics
import Cohort.Control

/-! Export literal words and the computed columns for external comparison.
The kernel proof of the classification and census does not import this file. -/
open AtlasCohort

def spelling (w : TurmiteLean.Highways.Word) : String :=
  String.ofList (w.turns.map fun c => if c == .left then 'L' else 'R')

def main (args : List String) : IO Unit := do
  let rows := if args == ["--control"] then [Control.row] else cohort
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome"
  for r in rows do
    let flag := if r.primitive then 1 else 0
    let first := (r.first.map toString).getD ""
    let outcome := if r.flex then "flexible" else "rigid"
    IO.println s!"{spelling r.literal},{spelling r.trace},{flag},{r.p},{r.v.1},{r.v.2},{r.m},{first},{outcome}"
