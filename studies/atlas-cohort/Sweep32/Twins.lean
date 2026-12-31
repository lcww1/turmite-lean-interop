import SwitchGuard.Base
import TurmiteInterop.DoubleLoss

/-! Two successive southeast joint losses. The first replacement becomes
the second departure. These tiny walks need no long replay. -/
namespace AtlasFrontier.SwitchGuard.Twins
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxHeartbeats 3000000

-- Check the word directly to avoid importing the entire earlier trajectory.
private theorem first_three : FirstChange word 3 := by
  refine ⟨by decide,?_,by decide⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

private theorem extreme {t i : Nat} {z : Cell} (le : i ≤ t) (hit : pos word blank i = z)
    (test : ((List.range (t+1)).all fun j =>
      decide (Beyond true false z (pos word blank j) → pos word blank j = z)) = true) :
    Extreme true false (Reached word t) z := by
  refine ⟨⟨i,le,hit⟩,?_⟩
  rintro _ ⟨j,h,rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp test j (List.mem_range.mpr (by omega)))

theorem odd : Joint word true false (-1,-2) (0,-1) 51 := by
  have a : Extreme true false (Reached word 51) (-1,-2) :=
    extreme (i:=49) (by decide) (by decide +kernel) (by decide +kernel)
  have c : Extreme true false (Reached word 51) (0,-1) :=
    extreme (i:=51) (by decide) (by decide +kernel) (by decide +kernel)
  exact (a.together_iff c (by decide)).mpr (by unfold Outer; decide +kernel)

theorem even : Joint word true false (1,0) (0,-2) 52 := by
  have a : Extreme true false (Reached word 52) (1,0) :=
    extreme (i:=21) (by decide) (by decide +kernel) (by decide +kernel)
  have c : Extreme true false (Reached word 52) (0,-2) :=
    extreme (i:=52) (by decide) (by decide +kernel) (by decide +kernel)
  exact (a.together_iff c (by decide)).mpr (by unfold Outer; decide +kernel)

theorem consecutive : DoubleStep word 51 ∧ DoubleStep word 52 ∧ ¬ DoubleStep word 53 := by
  have a : DoubleStep word 51 := ⟨_,_,_,_,by decide,odd⟩
  have b : DoubleStep word 52 := ⟨_,_,_,_,by decide,even⟩
  exact ⟨a,b,no_three _ _ a b⟩

theorem counts :
    rank (pos word blank) (0,-1) 51 = 3 ∧ rank (pos word blank) (0,-2) 52 = 0 := by
  constructor
  · exact odd.count (i:=49) (by decide) (by decide +kernel) first_three
      (by decide) (by decide) (by decide +kernel)
  · have count := even.distance_count (by decide) (by decide +kernel)
      first_three (by decide)
    dsimp only at count
    rw [show pos word blank (52+1) = (1,-2) by decide +kernel] at count
    exact count

/-- The general two-step result gives both counts again, without
supplying a visit time, distance or lower bound on either clock. -/
theorem from_pair :
    rank (pos word blank) (0,-1) 51 = 3 ∧ rank (pos word blank) (0,-2) 52 = 0 := by
  have pair := consecutive.1.counts consecutive.2.1 first_three
  rw [show pos word blank 51 = (0,-1) by decide +kernel,
    show pos word blank (51+1) = (0,-2) by decide +kernel] at pair
  exact pair

/-- Even if every extreme in every order has the maximum number of
departures, one of them can be displaced from elsewhere one move later. -/
def at25 : Bool → Bool → List Cell
  | false, false => [(-1,-1)]
  | false, true  => [(0,1),(-1,0)]
  | true, false  => [(1,0),(0,-1)]
  | true, true   => [(1,1)]

theorem census25 (sx sy : Bool) (z : Cell) :
    (Extreme sx sy (Reached word 25) z ↔ z ∈ at25 sx sy) ∧
    (z ∈ at25 sx sy → rank (pos word blank) z 25 = 3) := by
  have inside : ((at25 sx sy).all fun a =>
      decide (rank (pos word blank) a 25 = 3 ∧
       ((List.range 26).any fun i => pos word blank i == a) = true ∧
       ((List.range 26).all fun i =>
         decide (Beyond sx sy a (pos word blank i) → pos word blank i = a)) = true)) = true := by
    cases sx <;> cases sy <;> decide +kernel
  have cover : ((List.range 26).all fun i =>
      (at25 sx sy).any fun a => decide (Beyond sx sy (pos word blank i) a)) = true := by
    cases sx <;> cases sy <;> decide +kernel
  have listed (a : Cell) (h : a ∈ at25 sx sy) :
      Extreme sx sy (Reached word 25) a ∧ rank (pos word blank) a 25 = 3 := by
    obtain ⟨n,hit,clear⟩ := of_decide_eq_true (List.all_eq_true.mp inside a h)
    obtain ⟨i,mem,eq⟩ := List.any_eq_true.mp hit
    have lt := List.mem_range.mp mem
    refine ⟨⟨⟨i,by omega,beq_iff_eq.mp eq⟩,?_⟩,n⟩
    rintro _ ⟨j,le,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp clear j (List.mem_range.mpr (by omega)))
  refine ⟨⟨?_,fun h => (listed z h).1⟩,fun h => (listed z h).2⟩
  rintro ⟨⟨i,le,rfl⟩,e⟩
  obtain ⟨a,mem,over⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp cover i (List.mem_range.mpr (by omega)))
  exact e a (listed a mem).1.1 (of_decide_eq_true over) ▸ mem

theorem loss26 :
    (∀ sx sy z, Extreme sx sy (Reached word 25) z → rank (pos word blank) z 25 = 3) ∧
    pos word blank 25 = (-1,0) ∧ pos word blank 26 = (-1,1) ∧
    Joint word false true (0,1) (-1,0) 25 := by
  have e := (census25 false true (0,1)).1.mpr (by decide)
  have f := (census25 false true (-1,0)).1.mpr (by decide)
  exact ⟨fun sx sy z h => (census25 sx sy z).2 ((census25 sx sy z).1.mp h),
    by decide +kernel,by decide +kernel,
    (e.together_iff f (by decide)).mpr (by unfold Outer; decide +kernel)⟩

end AtlasFrontier.SwitchGuard.Twins
