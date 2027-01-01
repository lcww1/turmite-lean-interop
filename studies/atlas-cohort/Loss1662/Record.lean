import Loss1662.Ink
import Loss1662.Schedule
import TwoWait

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TurmiteInterop.Interruptions

/-- One half-open interval of offsets on which both lists of multipliers
and the two relevant hull edges are constant. Keep physical coordinates. -/
structure Span where
  lo : Nat
  stop : Nat
  L : Int
  H : Int
  ms : List Nat
  shared : List Cell
  kept : List Cell
  cuts : List Nat

def Span.Has (s : Span) (i : Nat) := s.lo ≤ i ∧ i < s.stop

def Span.stable (s : Span) : Bool :=
  decide (1270 ≤ s.lo ∧ s.lo < s.stop ∧ s.stop ≤ 18688) &&
  s.ms == live s.lo &&
  (candidates.all fun m => (pauses m).all fun e =>
    decide (e.2 ≤ s.lo ∨ s.stop ≤ e.1 ∨ e.1 ≤ s.lo ∧ s.stop ≤ e.2)) &&
  ((List.range' 1 28).all fun k => decide (firstPass k ≤ s.lo ∨ s.stop ≤ firstPass k)) &&
  ((List.range' (s.lo/260) ((s.stop-1)/260+1-s.lo/260)).all fun n =>
    plan.all fun g => decide (n*260+g.stop ≤ s.lo ∨ s.stop ≤ n*260+g.lo ∨
      axis.high g.box + (n:Int)*axis.u = s.H ∧ axis.low g.box + (n:Int)*axis.u = s.L))

def Span.waits (s : Span) :=
  (List.range' 1 67).filter fun m => decide (s.lo < initialWait m)

def move (m : Nat) (z : Cell) : Cell := (z.1+m*2,z.2-m*2)

def Span.floor (s : Span) (x : Int) (m : Nat) :=
  -(s.H+((m-1:Nat):Int)*2+((x-s.L)/(m*2))*(m*2))

def roof (x : Int) (m : Nat) := max (cap x) (cap (x+m*2)+m*2)

def Span.column (s : Span) (x : Int) : List Cell :=
  let low := s.ms.foldr (fun m => max (s.floor x m)) (s.floor x (s.ms.headD 1))
  let high := s.ms.foldr (fun m => min (roof x m)) 266
  (List.range (high-low+1).toNat).map fun j => (x,low+(j:Nat))

def Span.scan (s : Span) :=
  (List.range (571-s.L).toNat).flatMap fun u => s.column (s.L+(u:Nat))

def Span.test (s : Span) (z : Cell) (m : Nat) : Bool :=
  decide (z.1+z.2 < 690 ∧ 438 ≤ z.1 ∧ z.2 ≤ 266 ∧ s.L ≤ z.1 ∧ s.floor z.1 m ≤ z.2)
    && value z != value (move m z)

def Span.valid (s : Span) : Bool :=
  if s.ms.length < 2 then decide (s.shared = [] ∧ s.kept = [] ∧ s.cuts = []) else
  (s.scan.all fun z => known z && s.ms.all fun m => known (move m z)) &&
  s.shared == s.scan.filter (fun z => s.ms.all (s.test z)) &&
  (s.shared.all fun z => decide (-s.H-132 ≤ z.2) && s.waits.all fun m => known (move m z)) &&
  s.kept == s.shared.filter (fun z => s.waits.all (s.test z)) &&
  s.cuts == (if s.shared.isEmpty then [] else
    s.waits.filter fun m => s.shared.all fun z => !s.test z m)

end AtlasFrontier.LastFailure.Loss1662
