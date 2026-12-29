import Frontier1124.Verified

/-! For inspection, export all paired observations from an independent
step-by-step sparse replay. This bypasses all substitutions. -/
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier AtlasFrontier.Short.Through1124

def code (a : Snapshot) :=
  let d := match a.heading with
    | .north => 0 | .east => 1 | .south => 2 | .west => 3
  s!"{a.cell.1}:{a.cell.2}:{d}:{read wide a.board a.cell}"

def main : IO Unit := do
  IO.println "rule,earlier,later,source,target"
  for l in [longer] do
    let word := String.ofList (l.rule.turns.map fun t => if t == .left then 'L' else 'R')
    let mut a := initial
    let mut path : Array String := #[]
    for _ in [:16384] do
      path := path.push (code a)
      let some b := advance wide l.rule a
        | throw (IO.userError s!"Out of bounds on {word}")
      a := b
    unless a == l.last do throw (IO.userError s!"Wrong endpoint on {word}")
    path := path.push (code a)
    for b in l.edges do
      let src := String.intercalate "|" (path.extract b.earlier (b.earlier+17)).toList
      let dst := String.intercalate "|" (path.extract b.later (b.later+17)).toList
      IO.println s!"{word},{b.earlier},{b.later},{src},{dst}"
