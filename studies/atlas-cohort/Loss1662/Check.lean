import GapBlank.Covers
import Loss1662.Strips

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open GapBlank.Covers

def Strip.good (b : Strip) (s : Span) :=
  check s.shared s.waits b.erasers b.left b.right s.test

theorem pairs : (book.all fun s => strips.all fun b =>
    decide (b.stop ≤ s.lo ∨ s.stop ≤ b.lo) || b.good s) = true := by
  decide +kernel

def regular (l : List Nat) := (List.range' 39 29).all fun j => decide (j ∈ l ↔ 39 ∈ l)

def Strip.legal (b : Strip) :=
  decide (3090 ≤ b.lo ∧ b.stop ≤ 12710) &&
  ((b.erasers ++ b.left ++ b.right).all fun j => decide (15 ≤ j ∧ j ≤ 67)) &&
  (b.left.all fun j => decide (j ∉ b.right ∧ j ∉ b.erasers)) &&
  (b.right.all fun j => decide (j ∉ b.erasers)) &&
  regular b.erasers && regular b.left && regular b.right

theorem legal {b : Strip} (mem : b ∈ strips) : b.legal := by
  have all : strips.all Strip.legal = true := by decide +kernel
  exact List.all_eq_true.mp all _ mem

end AtlasFrontier.LastFailure.Loss1662
