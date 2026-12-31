import GainFiftySix.Layout
import TurmiteInterop.Itinerary
import GainThirtyTwo.Capture

/-! Translate the test on 37 sites into conditions on departure
counts after the saved endpoint. This gives a necessary lower bound
on moves at the probe sites for every accepting continuation. -/
namespace AtlasFrontier.GainFiftySix
open TurmiteInterop GainTwentyFour GainTwentyFour.Columns
open GainThirtyTwo.Projection (view accepted_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

abbrev visits (n : Nat) (z : Cell) := Itinerary.rank (pos w saved) z n
def offset (z : Cell) := if z = (-169,90) then 1 else 0
def required (z : Cell) := digit z - offset z

theorem probe_start {z : Cell} (mem : z ∈ tests) : saved.symbols z = offset z := by
  have ok : tests.all (fun a => decide (saved.symbols a = offset a)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok z mem)

theorem update (valid : Valid w saved) {z : Cell} (mem : z ∈ tests) (n : Nat) :
    (walk w saved n).symbols z = (offset z + visits n z) % 7 := by
  change ink w saved n z = _
  rw [Itinerary.ink_rank (X := pos w saved) valid (fun _ _ => rfl),probe_start mem]
  rfl

/-- The endpoint projection accepts exactly these pose and count conditions. -/
theorem view_visits (valid : Valid w saved) (n : Nat) :
    (view (walk w saved n)).accepts = true ↔
      Probe.pose (walk w saved n) = top ∧
      (∀ z ∈ sample, visits n z % 7 = required z) ∧
      (∀ z ∈ stripe, right (visits n z % 7)) := by
  have small (z : Cell) : (walk w saved n).symbols z < 8 :=
    Nat.lt_trans (show (walk w saved n).symbols z < 7 from valid_walk valid n z) (by decide)
  simp only [GainThirtyTwo.Projection.Reading.accepts,Bool.and_eq_true,decide_eq_true_eq]
  simp only [view,accepted_iff small]
  apply and_congr Iff.rfl
  constructor <;> rintro ⟨digits,turns⟩
  · constructor
    · intro z mem
      have eq := digits z mem
      rw [update valid (List.mem_append.mpr (Or.inl mem))] at eq
      unfold required
      by_cases same : z = (-169,90)
      · subst z
        rw [show digit (-169,90) = 6 by decide]
        rw [show digit (-169,90) = 6 by decide] at eq
        simp only [offset,ite_true] at eq ⊢
        omega
      simpa only [offset,ite_eq_right same,Nat.zero_add,Nat.sub_zero] using eq
    · intro z mem
      have eq := turns z mem
      have ne : z ≠ (-169,90) := fun a => (by decide : (-169,90) ∉ stripe) (a ▸ mem)
      rw [update valid (List.mem_append.mpr (Or.inr mem)),offset,ite_eq_right ne,Nat.zero_add] at eq
      exact eq
  · constructor
    · intro z mem
      rw [update valid (List.mem_append.mpr (Or.inl mem))]
      have eq := digits z mem
      unfold required at eq
      by_cases same : z = (-169,90)
      · subst z
        rw [show digit (-169,90) = 6 by decide]
        rw [show digit (-169,90) = 6 by decide] at eq
        simp only [offset,ite_true] at eq ⊢
        omega
      simpa only [offset,ite_eq_right same,Nat.zero_add,Nat.sub_zero] using eq
    · intro z mem
      have ne : z ≠ (-169,90) := fun a => (by decide : (-169,90) ∉ stripe) (a ▸ mem)
      rw [update valid (List.mem_append.mpr (Or.inr mem)),offset,ite_eq_right ne,Nat.zero_add]
      exact turns z mem

private theorem sum_lower {u v : Cell → Nat} {zs : List Cell} (le : ∀ z ∈ zs, u z ≤ v z) :
    (zs.map u).sum ≤ (zs.map v).sum := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le _ (List.mem_cons_self ..))
      (ih (fun a mem => le _ (List.mem_cons_of_mem _ mem)))

/-- A lower bound from the phases alone. Geometric realizability is a
separate constraint. The 31 and 6 sites are disjoint by Columns.count. -/
theorem visits_needed (valid : Valid w saved) {n : Nat}
    (ok : (view (walk w saved n)).accepts = true) :
    visits n (-169,90) % 7 = 5 ∧ 79 ≤ (sample.map (visits n)).sum ∧
    12 ≤ (stripe.map (visits n)).sum ∧ 91 ≤ (tests.map (visits n)).sum := by
  obtain ⟨_,digits,turns⟩ := (view_visits valid n).mp ok
  have a : 79 ≤ (sample.map (visits n)).sum := by
    rw [show 79 = (sample.map required).sum by decide +kernel]
    apply sum_lower
    intro z mem
    rw [← digits z mem]
    exact Nat.mod_le _ _
  have b : 12 ≤ (stripe.map (visits n)).sum := by
    rw [show 12 = (stripe.map (fun _ => 2)).sum by decide]
    apply sum_lower
    intro z mem
    have h := turns z mem
    unfold Columns.right at h
    omega
  refine ⟨?_,a,b,?_⟩
  · rw [digits _ (by decide +kernel)]
    decide
  rw [tests,List.map_append,List.sum_append]
  omega

end AtlasFrontier.GainFiftySix
