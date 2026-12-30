module

public import TurmiteInterop.GuardedTransfer

/-! A one-phase walk erases all evidence of its departures. -/
@[expose] public section
namespace TurmiteInterop.Tests.Guarded
open SparseReplay GuardedReplay
set_option autoImplicit false

def left : Word := ⟨[.left],by decide⟩
def box : Replay.Frame := ⟨-1,-1,2,2,1⟩
def forbidWest (z : Cell) := decide (z.1 ≥ 0)
def west : Snapshot := ⟨(-1,0),.west,.empty⟩

example : Guarded (fun _ => false) box left initial initial 0 :=
  GuardedReplay.certify (by decide +kernel)

example : Guarded forbidWest box left initial west 1 :=
  GuardedReplay.certify (by decide +kernel)

example : GuardedReplay.check forbidWest box left initial 1 initial = false := by decide +kernel

example : Segment box left initial initial 4 := MovingReplay.certify (by decide +kernel)

example : GuardedReplay.check forbidWest box left initial 4 initial = false := by decide +kernel

example : ¬ Guarded forbidWest box left initial initial 4 := by
  intro h
  exact Bool.false_ne_true (h.from_blank.2 1 (by decide))

example : Guarded (fun _ => true) box left initial initial 4 :=
  (Guarded.append
    (show Guarded (fun _ => true) box left initial west 1 from GuardedReplay.certify (by decide +kernel))
    (show Guarded (fun _ => true) box left west initial 3 from GuardedReplay.certify (by decide +kernel)))

end TurmiteInterop.Tests.Guarded
