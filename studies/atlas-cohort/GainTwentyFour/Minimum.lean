import GainTwentyFour.Classes

/-! Exactly 37 site probes suffice on each accepting input. We quantify
over all valid guarded tapes, with the pose given. No lower bound on
compressed comparisons or on blank-orbit certificates is intended. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536

def tests : List Cell := sample ++ stripe

theorem count : tests.Nodup ∧ tests.length = 37 := by decide +kernel

theorem allowed (z : Cell) (hz : z ∈ tests) : allow z = true := by
  have h : tests.all allow = true := by decide +kernel
  exact List.all_eq_true.mp h z hz

variable {s : State}

/-- At an accepting input, changing just one of the 37 sites suffices to
reject. Even the three zero digits can matter. -/
theorem Candidate.essential (c : Candidate s) {z : Cell} (hz : z ∈ tests) :
    ∃ u, Valid w u ∧ Early u ∧ (Painted s → Painted u) ∧
      (∀ y, y ≠ z → u.symbols y = s.symbols y) ∧ ¬ Target (walk w u 62) := by
  let v := if digit z = 0 then 1 else 0
  let u : State := {s with symbols := fun y => if y = z then v else s.symbols y}
  have off (y : Cell) (ne : y ≠ z) : u.symbols y = s.symbols y := ite_eq_right ne
  have valid : Valid w u := by
    intro y
    by_cases same : y = z
    · subst y
      change (if z = z then v else s.symbols z) < 7
      simp only [v,ite_true]
      split <;> decide
    rw [off y same]
    exact c.valid _
  have h : Early u := by
    refine ⟨c.early.head,?_⟩
    intro y hy
    have ne : y ≠ z := by
      rintro rfl
      rw [allowed y hz] at hy
      contradiction
    exact (off _ ne).trans (c.early.clear _ hy)
  refine ⟨u,valid,h,?_,off,?_⟩
  · rintro ⟨xs,paint⟩
    refine ⟨z :: xs,?_⟩
    intro y hy
    simp only [List.mem_cons,not_or] at hy
    exact (off _ hy.1).trans (paint y hy.2)
  intro hit
  obtain ⟨digits,right⟩ := (target_iff h valid).mp hit
  have changed : u.symbols z = v := ite_eq_left rfl
  rcases List.mem_append.mp hz with mem|mem
  · have bad := (digits z mem).symm.trans changed
    unfold v at bad
    split at bad <;> omega
  · have bad := right z mem
    rw [changed] at bad
    unfold Columns.right v at bad
    split at bad <;> omega

/-- A list of sites certifies success if every other guarded input
agreeing there must enter. -/
def Certifies (s : State) (xs : List Cell) :=
  ∀ u, Valid w u → Early u → (∀ z ∈ xs, u.symbols z = s.symbols z) → Target (walk w u 62)

theorem Candidate.certifies_iff (c : Candidate s) (xs : List Cell) :
    Certifies s xs ↔ tests ⊆ xs := by
  constructor
  · intro cert z hz
    apply Classical.byContradiction
    intro missing
    obtain ⟨u,valid,early,_,off,no⟩ := c.essential hz
    exact no (cert u valid early fun y hy => off _ (by rintro rfl; contradiction))
  intro sub u valid early agrees
  obtain ⟨digits,right⟩ := (target_iff c.early c.valid).mp c.hit
  apply (target_iff early valid).mpr
  refine ⟨fun z hz => (agrees z (sub (List.mem_append_left _ hz))).trans (digits z hz),?_⟩
  intro z hz
  rw [agrees z (sub (List.mem_append_right _ hz))]
  exact right z hz

theorem Candidate.minimum (c : Candidate s) (xs : List Cell) (cert : Certifies s xs) :
    37 ≤ xs.length := by
  rw [← count.2]
  exact count.1.length_le_of_subset ((c.certifies_iff xs).mp cert)

end AtlasFrontier.GainTwentyFour.Columns
