module

public import TurmiteInterop.Bridge

/-! Construct a valid finite start with a pose and a list of marked cells. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop

/-- Each supplied phase is in range by construction. -/
abbrev Marks (w : Word) := List (Cell × Fin w.turns.length)

/-- The first mention of a cell wins. Unspecified cells have phase zero. -/
def phaseAt (w : Word) (z : Cell) : Marks w → Nat
  | [] => 0
  | (c,a)::cs => if z = c then a.val else phaseAt w z cs

/-- Start at any pose, with the given phase overrides on a blank background. -/
def seed (w : Word) (c : Cell) (d : Side) (marks : Marks w) : State :=
  ⟨c,d,fun z => phaseAt w z marks⟩

variable {w : Word} {c : Cell} {d : Side} {marks : Marks w}

/-- No range proof is needed when applying a transfer theorem to a seed. -/
theorem valid_seed : Valid w (seed w c d marks) := by
  intro z
  change phaseAt w z marks < w.turns.length
  induction marks with
  | nil => exact List.length_pos_iff.mpr w.nonempty
  | cons a l ih =>
    rw [phaseAt]
    split
    · exact a.2.isLt
    · exact ih

/-- A seed is supported on the listed sites, even if there are duplicates. -/
theorem painted_seed : Painted (seed w c d marks) := by
  refine ⟨marks.map Prod.fst, fun z hz => ?_⟩
  change phaseAt w z marks = 0
  induction marks with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    rw [phaseAt, ite_eq_right hz.1]
    exact ih hz.2

end TurmiteInterop
