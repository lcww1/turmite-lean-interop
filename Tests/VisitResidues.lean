module

public import TurmiteInterop.VisitResidues

@[expose] public section
namespace TurmiteInterop.Tests.VisitResidues
open Itinerary Itinerary.Residue
set_option autoImplicit false

def w : Word := ⟨[.left,.right],by decide⟩
def marked : State := {blank with symbols := fun z => if z = (0,0) then 1 else 0}

/-- From the marked origin the ant turns right and leaves a zero.
Zero ink at the end does not imply zero visits. -/
theorem wrap :
    ink w marked 1 (0,0) = 0 ∧
    ((block (pos w marked) 0 1).map (driftKey (2,0))).count (0,0) % 2 = 1 := by
  have valid : Valid w marked := by
    intro z
    simp [marked,w]
    split <;> decide
  have h := isolated (N:=0) (n:=1) (z:=(0,0)) (v:=(2,0)) valid
    (fun i hi _ => by rw [show i = 0 by omega]; rfl)
  let c := ((block (pos w marked) 0 1).map (driftKey (2,0))).count (0,0)
  change ink w marked 1 (0,0) = (1+c)%2 at h
  have finish : ink w marked 1 (0,0) = 0 := by decide +kernel
  change _ ∧ c%2 = 1
  exact ⟨finish,by omega⟩

/-- The first two departures are at different cells in a single
horizontal class. Their combined count is zero modulo two. -/
theorem pair :
    ((block (pos w blank) 0 2).map (driftKey (1,0))).count (0,0) % 2 = 0 := by
  have h := grouped (sites:=[(0,0),(-1,0)]) (v:=(1,0)) (z:=(0,0)) (s:=blank)
    (w:=w) (N:=0) (n:=2) (by decide) (by
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel)
  have finish : total w blank 2 [(0,0),(-1,0)] % 2 = 0 := by decide +kernel
  rw [show w.turns.length = 2 from rfl,show 0+2 = 2 from rfl,finish] at h
  change 0 = (0 + ((block (pos w blank) 0 2).map (driftKey (1,0))).count (0,0)) % 2 at h
  rw [Nat.zero_add] at h
  exact h.symm

end TurmiteInterop.Tests.VisitResidues
