module

public import Tests.BusyAntGeometry

/-!
# Minimum initial paint for the standard binary highway

Positions, headings and reads must translate from the exact clock T.
The first full period must spell the specified rotation of the standard
word. No starting pose, drift, embedding or list of eligible phases is
supplied to the minimum theorems.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Tests.BusyAnt
open Onset SmallSeeds
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- Count every initially nonzero cell, exactly once. -/
def PaintCount (s : State) (k : Nat) : Prop :=
  ∃ xs : List Cell, xs.Nodup ∧ xs.length = k ∧ ∀ z, z ∈ xs ↔ s.symbols z ≠ 0

/-- An actual standard highway at phase j with exact full observation onset T. -/
def Standard (s : State) (T j : Nat) : Prop :=
  Valid binary s ∧ j < 104 ∧ letters s T = cycle.rotateLeft j ∧
    ∃ v : Cell, v ≠ (0,0) ∧ ObservationStart binary s 104 v T

def Attains (T j k : Nat) : Prop := ∃ s, Standard s T j ∧ PaintCount s k

def MinimumPaint (T k : Nat) : Prop :=
  (∃ j, Attains T j k) ∧ ∀ j m, Attains T j m → k ≤ m

variable {s : State} {j k : Nat}

theorem lower_zero (h : Standard s 0 j) (count : PaintCount s k) :
    11 ≤ k ∧ (k = 11 → j = 44 ∨ j = 77) := by
  obtain ⟨ok,hj,word,_⟩ := h
  obtain ⟨xs,_,rfl,hx⟩ := count
  exact FirstReads.immediate (place_injective _ _) hj (actual_block ok word)
    (fun x => (hx x).mpr)

theorem lower_one (h : Standard s 1 j) (count : PaintCount s k) :
    13 ≤ k ∧ (k = 13 → j = 39) := by
  obtain ⟨ok,hj,word,v,_,entry⟩ := h
  obtain ⟨xs,_,rfl,hx⟩ := count
  exact FirstReads.one (place_injective _ _) (eligible_of_entry ok hj word entry)
    (actual_one ok hj word entry) (fun x => (hx x).mpr)

private theorem seeded {xs : List Cell} (z : Cell) (h : Side)
    (nd : xs.Nodup) (len : xs.length = k) : PaintCount (SmallSeeds.seed z h xs) k := by
  refine ⟨xs,nd,len,fun x => ?_⟩
  by_cases hit : x ∈ xs <;> simp [SmallSeeds.seed,hit]

theorem witness44 : Attains 0 44 11 :=
  ⟨seed44,⟨SmallSeeds.ok _ _ _,by decide,phases.1,(2,-2),by decide,
      ⟨immediate44,fun n _ => Nat.zero_le n⟩⟩,seeded _ _ sizes.1 sizes.2.1⟩

theorem witness77 : Attains 0 77 11 :=
  ⟨seed77,⟨SmallSeeds.ok _ _ _,by decide,phases.2,(2,2),by decide,
      ⟨immediate77,fun n _ => Nat.zero_le n⟩⟩,seeded _ _ sizes.2.2.1 sizes.2.2.2⟩

theorem witness39 : Attains 1 39 13 :=
  ⟨seed39,⟨SmallSeeds.ok _ _ _,by decide,data39.2.2.1,(2,2),by decide,entry39⟩,
    seeded _ _ data39.1 data39.2.1⟩

theorem minimum_zero : MinimumPaint 0 11 := by
  refine ⟨⟨44,witness44⟩,?_⟩
  rintro j m ⟨s,h,hc⟩
  exact (lower_zero h hc).1

theorem minimum_one : MinimumPaint 1 13 := by
  refine ⟨⟨39,witness39⟩,?_⟩
  rintro j m ⟨s,h,hc⟩
  exact (lower_one h hc).1

theorem optimal_zero (j : Nat) : Attains 0 j 11 ↔ j = 44 ∨ j = 77 := by
  constructor
  · rintro ⟨s,h,hc⟩
    exact (lower_zero h hc).2 rfl
  · rintro (rfl|rfl)
    · exact witness44
    · exact witness77

theorem optimal_one (j : Nat) : Attains 1 j 13 ↔ j = 39 := by
  constructor
  · rintro ⟨s,h,hc⟩
    exact (lower_one h hc).2 rfl
  · rintro rfl
    exact witness39

end TurmiteInterop.Tests.BusyAnt
