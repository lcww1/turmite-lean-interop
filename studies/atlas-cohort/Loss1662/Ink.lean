import Loss1662.Data
import GapBlank.Slice

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- No assumption about the unmarked part of the exterior except
the existing domination certificate and these 139 readings. -/
structure Entry (T : Nat) : Prop extends ArrivalWithMarks T where
  reads : ∀ z k, (z,k) ∈ samples.flatten → phase T z = k

theorem size : samples.flatten.length = 139 := by decide

def outside (z : Cell) : Bool := decide (570 < z.1 ∨ cap z.1 < z.2)
def known (z : Cell) := outside z || (samples.get z).isSome
def value (z : Cell) := if outside z then 0 else (samples.get z).getD 0

private theorem ceiling : ((List.range' 438 133).all fun x =>
    marks.all fun v => decide (v.1 ≤ 570 ∧ ((x:Int) ≤ v.1 → v.2 ≤ cap x))) = true := by
  decide +kernel

variable {T m : Nat} {z : Cell} (c : Entry T)
include c

theorem ink (q : axis.Q z) (off : axis.idle z) (h : phase T z ≠ 0) :
    z.1 ≤ 570 ∧ z.2 ≤ cap z.1 := by
  obtain ⟨v,mem,l,r⟩ := c.exterior.dominates z q off h
  rw [X,X] at l
  rw [Y,Y] at r
  rw [quad] at q
  have f (x : Nat) (hx : x ∈ List.range' 438 133) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ceiling x hx) v mem)
  have b := (f 438 (List.mem_range'.mpr ⟨0,by decide,rfl⟩)).1
  have a := (f z.1.toNat (List.mem_range'.mpr ⟨z.1.toNat-438,by omega,by omega⟩)).2
  rw [Int.toNat_of_nonneg (by omega)] at a
  exact ⟨by omega,Int.le_trans (by omega) (a r)⟩

theorem exact_value (q : axis.Q z) (off : axis.idle z) (h : known z) :
    phase T z = value z := by
  unfold value
  split
  next h =>
    apply Classical.byContradiction;intro ne
    have e := ink c q off ne
    simp only [outside,decide_eq_true_eq] at h
    omega
  next no =>
    simp only [known,no,Bool.false_or] at h
    cases e : samples.get z with
    | none => simp [e] at h
    | some k => exact c.reads _ _ (Readings.found e)

theorem old : TwoWait.Entry T := by
  refine ⟨c.toArrivalWithMarks,?_,?_,?_,?_,?_,?_⟩
  · intro x l r
    have : x=466 ∨ x=467 ∨ x=468 := by omega
    rcases this with rfl|rfl|rfl <;>
      rw [exact_value c (by decide) (by decide) (by decide)] <;> decide
  all_goals rw [exact_value c (by decide) (by decide) (by decide)] <;> decide

end AtlasFrontier.LastFailure.Loss1662
