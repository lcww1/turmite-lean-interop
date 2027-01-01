module

public import TurmiteInterop.Interruptions

@[expose] public section
namespace TurmiteInterop.Tests.Interruptions
open TurmiteInterop.Interruptions
set_option autoImplicit false

def breaks : Intervals := [(5,8),(7,9),(14,15)]

def test (t : Nat) := 103 ≤ t ∧ contains breaks (t-100) = false

theorem interrupted (s : Nat) :
    Interrupted test s ↔ (105 ≤ s ∧ s < 109) ∨ s = 114 := by
  rw [of_schedule (P:=test) (first:=3) (stop:=15) (T:=100) (xs:=breaks)
    (by decide) (fun _ => Iff.rfl)]
  simp [contains, breaks]
  omega

theorem overlap :
    active (fun _ => breaks) [3,7] 7 = [3,7] ∧
    active (fun _ => breaks) [3,7] 9 = [] := by decide

end TurmiteInterop.Tests.Interruptions
