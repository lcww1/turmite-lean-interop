import TwoWait.Rays

/-! One-sided correctness suffices. Refuse an unknown reading. -/
namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

inductive Readings
  | empty
  | node (p : Cell) (k : Nat) (l r : Readings)

def Readings.flatten : Readings → List (Cell × Nat)
  | .empty => []
  | .node p k l r => (p,k) :: (l.flatten ++ r.flatten)

def Readings.get (z : Cell) : Readings → Option Nat
  | .empty => none
  | .node p k l r =>
    if z = p then some k else
    if z.1 < p.1 ∨ z.1 = p.1 ∧ z.2 < p.2 then l.get z else r.get z

theorem Readings.found {z : Cell} {k : Nat} {t : Readings} (h : t.get z = some k) :
    (z,k) ∈ t.flatten := by
  induction t with
  | empty => contradiction
  | node p v l r hl hr =>
    rw [get] at h
    simp only [flatten,List.mem_cons,List.mem_append]
    split at h
    · simp_all
    split at h
    · exact .inr (.inl (hl h))
    · exact .inr (.inr (hr h))

end AtlasFrontier.LastFailure.Loss1662
