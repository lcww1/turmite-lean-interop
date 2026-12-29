import Frontier.Windows

/-! Inputs to an optional numerical replay. No proof imports this file. -/
open TurmiteLean.Highways.Frontier TurmiteInterop.Itinerary

private def face : TurmiteLean.Side → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

def emit {b : Zone} {a z : Packed} {p m : Nat} {flex : Bool}
    (_ : AtlasFrontier.Evidence b a z p m flex) (clock : Nat) (win : AtlasFrontier.Window) : IO Unit := do
  let w := String.ofList (b.word.turns.map fun r => if r == .left then 'L' else 'R')
  let primitive := if AtlasCohort.primitive b.word.turns then 1 else 0
  let alt := (List.range b.word.turns.length).find? fun k =>
    k > 0 && (List.range m).all fun j =>
      b.word.turns[(k+j) % b.word.turns.length]? == b.word.turns[j % b.word.turns.length]?
  let first := (alt.map toString).getD ""
  let result := if flex then "flexible" else "rigid"
  let panel := b.frame
  let row := s!"{w},{w},{primitive},{p},{b.drift.1},{b.drift.2},{m},{first},{result}"
  let pose := s!"{clock},{a.cell.1},{a.cell.2},{face a.face}"
  let shape := s!"{panel.west},{panel.south},{panel.width},{panel.height}"
  let box := s!"{win.box.west},{win.box.south},{win.box.width},{win.box.height}"
  let targets := String.intercalate "|" ((win.targets b).map fun z => s!"{z.1}:{z.2}")
  IO.println s!"{row},{pose},{shape},{b.mask},{a.code},{box},{win.copies},{targets}"

def main : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock,x,y,heading,west,south,width,height,mask,code,xmin,ymin,spanx,spany,copies,targets"
  for (r,win) in AtlasFrontier.reports do
    emit r.proof r.clock win
