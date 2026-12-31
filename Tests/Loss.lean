module

public import TurmiteInterop.CornerOrders

/-! The first three moves of LR already displace a saturated site
from elsewhere. Column entry suffices even when the x coordinates tie. -/
@[expose] public section
namespace TurmiteInterop.Tests.Loss
open Itinerary Itinerary.Corner
set_option autoImplicit false

def w : Word := ⟨[.left,.right],by decide⟩

theorem origin : Extreme true false (Reached w 2) (0,0) := by
  refine ⟨⟨0,by decide,rfl⟩,?_⟩
  rintro _ ⟨i,h,rfl⟩ d
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · rfl
  all_goals exact False.elim (by revert d; decide +kernel)

example : rank (pos w blank) (0,0) 2 = 1 := by decide +kernel

example : ¬ Extreme true false (Reached w 3) (0,0) :=
  (origin.away_iff (by decide +kernel)).mpr (Or.inl (by
    unfold ColumnEntry
    decide +kernel))

example : ¬ RowEntry true false (0,0) (pos w blank 2) (pos w blank 3) := by
  unfold RowEntry
  decide +kernel

example : Extreme true true (Reached w 3) (0,0) := by
  have e : Extreme true true (Reached w 2) (0,0) := by
    refine ⟨origin.1,?_⟩
    rintro _ ⟨i,h,rfl⟩ d
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl
    · rfl
    all_goals exact False.elim (by revert d; decide +kernel)
  exact Classical.byContradiction fun bad =>
    (show ¬ Beyond true true (0,0) (pos w blank 3) by decide +kernel) (e.loss_iff.mp bad).1

/-- The first step loses the origin in both west-facing orders.
This attains the other possibility in the global bound. -/
theorem first (sy : Bool) :
    Extreme false sy (Reached w 0) (0,0) ∧ ¬ Extreme false sy (Reached w 1) (0,0) := by
  have e : Extreme false sy (Reached w 0) (0,0) := by
    refine ⟨⟨0,by decide,rfl⟩,?_⟩
    rintro _ ⟨i,h,rfl⟩ _
    have : i = 0 := by omega
    rw [this]
    rfl
  exact ⟨e,e.loss_iff.mpr (by cases sy <;> decide +kernel)⟩

end TurmiteInterop.Tests.Loss
