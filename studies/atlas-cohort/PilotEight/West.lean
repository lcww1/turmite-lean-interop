import Pilot172.LLRRRLLLLLLRRLRL
import PilotEight.Profile
import PilotEight.Two

/-! The first change of frame, including its approach from blank.
This part imports only the pilot trajectory and its first continuation. -/
namespace AtlasFrontier.PilotEight
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem west_of {k t : Nat} {s : Snapshot} {y : Int}
    (proof : Segment (box k) rule initial s t)
    (cell : s.cell = ((box k).west - 1,y)) (heading : s.heading = .west) :
    WestExit rule k t y := by
  refine ⟨proof.from_blank.2,?_,?_⟩
  · unfold pos
    rw [proof.from_blank.1]
    exact cell
  · unfold dir
    rw [proof.from_blank.1]
    exact heading

/-- Definitional matching of the entire trie at the handoff. -/
theorem start : Segment grid0 rule initial fromTwo 1048576 :=
  Pilot172.LLRRRLLLLLLRRLRL.replay

theorem first : Segment grid0 rule initial at1289317 1289317 :=
  start.append leg1289317

theorem west0 : WestExit rule 0 1289317 (-48) :=
  west_of first rfl rfl

theorem full_state : decode grid1 after1289317 = decode grid0 at1289317 :=
  Continue.Padding.decode_eq move1289317

/-- The old frame is sufficient for the landing, the new one for the
next departure. Padding preserves the entire state and earlier bound. -/
theorem two : Segment grid1 rule initial at2097152 2097152 :=
  (Continue.Padding.lift_segment first move1289317).append leg2097152

theorem at_two : pos rule blank 2097152 = (56,8) ∧ dir rule blank 2097152 = .north ∧
    old rule blank 2097152 = 3 := by
  unfold pos dir old
  rw [two.from_blank.1]
  decide +kernel

end AtlasFrontier.PilotEight
