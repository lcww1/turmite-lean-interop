module

public import Tests.BusyAnt

/-! Small witnesses for the standard cycle. Only three explicit boards are needed.
   North is positive y. The heading convention matches Tests.BusyAnt. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Tests.BusyAnt.SmallSeeds
open Onset Itinerary
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def seed (z : Cell) (h : Side) (xs : List Cell) : State :=
  ⟨z,h,fun x => if x ∈ xs then 1 else 0⟩

theorem ok (z : Cell) (h : Side) (xs : List Cell) : Valid binary (seed z h xs) := by
  intro c
  change (if c ∈ xs then 1 else 0) < 2
  split <;> decide

def xs44 : List Cell := [(-2,-2),(-2,-1),(-1,0),(0,1),(1,-2),(1,1),(2,-2),(2,0),(3,-1),(3,0),(4,0)]
def xs77 : List Cell := [(-3,-1),(-3,0),(-2,-2),(-2,0),(-2,1),(-2,2),(-2,3),(-1,-2),(-1,2),(0,1),(2,-1)]
def seed44 := seed (0,0) .north xs44
def seed77 := seed (0,0) .north xs77

theorem sizes : xs44.Nodup ∧ xs44.length = 11 ∧ xs77.Nodup ∧ xs77.length = 11 := by decide +kernel

def letters (s : State) (k : Nat) := (List.range 104).map fun i =>
    if old binary s (k+i) = 0 then 'R' else 'L'

theorem phases : letters seed44 0 = cycle.rotateLeft 44 ∧ letters seed77 0 = cycle.rotateLeft 77 := by decide +kernel

theorem immediate44 : Repeats binary seed44 0 104 (2,-2) :=
  checkReset_sound (paint := xs44) (xs := block binary seed44 0 104) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (fun _ hn => ite_eq_right hn) rfl (by decide +kernel)

theorem immediate77 : Repeats binary seed77 0 104 (2,2) :=
  checkReset_sound (paint := xs77) (xs := block binary seed77 0 104) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (fun _ hn => ite_eq_right hn) rfl (by decide +kernel)

def xs39 : List Cell := [(0,2),(0,3),(1,0),(1,4),(1,5),(1,6),(2,0),(2,1),(2,2),(2,5),(3,0),(3,3),(3,4)]
def seed39 := seed (0,-1) .west xs39

theorem data39 : xs39.Nodup ∧ xs39.length = 13 ∧ letters seed39 1 = cycle.rotateLeft 39 ∧
    pos binary seed39 1 = (0,0) ∧ dir binary seed39 1 = .north := by decide +kernel

theorem entry39 : ObservationStart binary seed39 104 (2,2) 1 := by
  have cv (z : Cell) (hn : z ∉ (0,-1)::xs39) : (step binary seed39).symbols z = 0 := by
    simp only [List.mem_cons,not_or] at hn
    change (if z = (0,-1) then (old binary seed39 0 + 1) % binary.turns.length else if z ∈ xs39 then 1 else 0) = 0
    rw [ite_eq_right hn.1,ite_eq_right hn.2]
  have tr : Repeats binary (step binary seed39) 0 104 (2,2) :=
    checkReset_sound (xs := block binary (step binary seed39) 0 104)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) cv rfl (by decide +kernel)
  have aux (k : Nat) : walk binary (step binary seed39) k = walk binary seed39 (1+k) := by
    exact join binary seed39 1 k
  constructor
  · intro t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    have h := tr j (Nat.zero_le _)
    simp only [pos,dir,old,aux,Nat.add_assoc] at h ⊢
    exact h
  · intro B h
    have ne : old binary seed39 (0+104) ≠ old binary seed39 0 := by decide +kernel
    exact Nat.lt_of_not_ge fun le => ne (h 0 le).2.2
end TurmiteInterop.Tests.BusyAnt.SmallSeeds
