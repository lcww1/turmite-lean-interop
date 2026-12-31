module

public import TurmiteInterop.FirstSquare
public import TurmiteInterop.TurnPrefix
public import TurmiteInterop.CornerCertificate

/-! Check both horizontal directions, the current head, a missed site and
a wrong count. The first landing has made zero departures. -/
@[expose] public section
namespace TurmiteInterop.Tests.Extreme
open Itinerary Itinerary.Corner SparseReplay
set_option autoImplicit false

def w : Word := ⟨[.right,.right,.left],by decide⟩

theorem change : FirstChange w 2 := by
  refine ⟨by decide,?_,by decide⟩
  intro j h
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl <;> decide

example (x y : Bool) :
    ∃ z, Itinerary.Corner.Extreme x y (Reached w 8) z ∧ rank (pos w blank) z 8 = 2 :=
  change.sharp x y

def grid : Replay.Frame := ⟨0,0,16,16,2⟩
def arrival : Snapshot := ⟨(1,0),.east,.node 1 .empty .empty⟩

example : Segment grid w initial arrival 1 := certify (by decide +kernel)

example : Marks.verify [((1,0),0)] true true grid arrival = true := by decide +kernel
example : Marks.verify [((1,0),1)] true true grid arrival = false := by decide +kernel
example : Marks.verify [((0,0),1)] true true grid arrival = false := by decide +kernel
example : Marks.verify [((0,0),1)] false true grid arrival = true := by decide +kernel
example : Marks.verify [((0,0),0)] false true grid initial = true := by decide +kernel
example : Marks.verify [] false true grid initial = false := by decide +kernel

/-- The words need not have the same length. The landing at 9
is the first difference for RRL and RRR, after a third departure. -/
def other : Word := ⟨[.right],by decide⟩

example : SamePath w other 8 := by
  apply TurnPrefix.suffices_for (k:=2)
  · intro i h
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> decide
  · intro i hi
    have ok : ((List.range 8).all fun j =>
        decide (rank (pos w blank) (pos w blank j) j < 2)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

example : ¬ SamePath w other 9 := by
  intro h
  have e := h.forces (k:=3) (z:=(0,0)) (by decide +kernel)
  exact absurd (e 2 (by decide)) (by decide)

end TurmiteInterop.Tests.Extreme
