module

public import TurmiteInterop.DoubleLoss

/-! A small example of a tied loss with both sites present before the three moves. -/
@[expose] public section
namespace TurmiteInterop.Tests.DoubleLoss
open Itinerary.Corner
set_option autoImplicit false

def w : Word := ⟨[.left,.left,.right,.left,.right],by decide⟩

private theorem present (z : Cell) (mem : z = (0,1) ∨ z = (-1,0)) :
    Extreme false true (Reached w 15) z := by
  constructor
  · rcases mem with rfl|rfl
    · exact ⟨11,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
  · have test : ((List.range 16).all fun i =>
        decide (Beyond false true z (pos w blank i) → pos w blank i = z)) = true := by
      rcases mem with rfl|rfl <;> decide +kernel
    rintro _ ⟨i,h,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp test i (List.mem_range.mpr (by omega)))

theorem sharp : Joint w false true (0,1) (-1,0) 17 := by
  apply ((present _ (.inl rfl)).third_iff (present _ (.inr rfl)) (by decide) rfl).mpr
  exact ⟨rfl,by unfold Outer; decide +kernel⟩

private theorem extreme {t i : Nat} {z : Cell} (le : i ≤ t) (hit : pos w blank i = z)
    (test : ((List.range (t+1)).all fun j =>
      decide (Beyond true false z (pos w blank j) → pos w blank j = z)) = true) :
    Extreme true false (Reached w t) z := by
  refine ⟨⟨i,le,hit⟩,?_⟩
  rintro _ ⟨j,h,rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp test j (List.mem_range.mpr (by omega)))

/-- The departure at clock two is a first visit even though the gap
from the origin to the joint landing is odd. -/
theorem early : Joint w true false (0,0) (-1,-1) 2 ∧
    FirstChange w 2 ∧ Itinerary.rank (pos w blank) (-1,-1) 2 = 0 := by
  have a : Extreme true false (Reached w 2) (0,0) :=
    extreme (i:=0) (by decide) rfl (by decide +kernel)
  have c : Extreme true false (Reached w 2) (-1,-1) :=
    extreme (i:=2) (by decide) rfl (by decide +kernel)
  refine ⟨(a.together_iff c (by decide)).mpr (by unfold Outer; decide +kernel),
    ⟨by decide,?_,by decide⟩,by decide +kernel⟩
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl|rfl <;> rfl

theorem odd : Joint w true false (-1,-2) (0,-1) 35 := by
  have a : Extreme true false (Reached w 35) (-1,-2) :=
    extreme (i:=33) (by decide) (by decide +kernel) (by decide +kernel)
  have c : Extreme true false (Reached w 35) (0,-1) :=
    extreme (i:=35) (by decide) (by decide +kernel) (by decide +kernel)
  exact (a.together_iff c (by decide)).mpr (by unfold Outer; decide +kernel)

theorem even : Joint w true false (1,0) (0,-2) 36 := by
  have a : Extreme true false (Reached w 36) (1,0) :=
    extreme (i:=13) (by decide) (by decide +kernel) (by decide +kernel)
  have c : Extreme true false (Reached w 36) (0,-2) :=
    extreme (i:=36) (by decide) (by decide +kernel) (by decide +kernel)
  exact (a.together_iff c (by decide)).mpr (by unfold Outer; decide +kernel)

theorem consecutive : DoubleStep w 35 ∧ DoubleStep w 36 ∧ ¬ DoubleStep w 37 := by
  have a : DoubleStep w 35 := ⟨_,_,_,_,by decide,odd⟩
  have b : DoubleStep w 36 := ⟨_,_,_,_,by decide,even⟩
  exact ⟨a,b,no_three _ _ a b⟩

theorem both_counts :
    Itinerary.rank (pos w blank) (pos w blank 35) 35 = 2 ∧
    Itinerary.rank (pos w blank) (pos w blank 36) 36 = 0 :=
  consecutive.1.counts consecutive.2.1 early.2.1

end TurmiteInterop.Tests.DoubleLoss
