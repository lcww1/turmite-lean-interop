import PilotSixteen.Block15581184
import PilotSixteen.Bounds

/-! The enlarged frame hides a second, independent obstruction. Recover
the earlier y bound from a single replayed tape and a 784-move guard. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.SparseReplay
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

def below (z : Cell) := decide (z.2 < 160)

def checkNorth (a : Snapshot) (n : Nat) : Bool :=
  match GuardedReplay.loop below grid6 rule n (MovingReplay.Cursor.start a) with
  | none => false
  | some b => decide (b.cell = (-22,160) ∧ b.heading = .north)

theorem north_guard : ∃ b, GuardedReplay.Guarded below grid6 rule at15565824 b 784 ∧
    b.cell = (-22,160) ∧ b.heading = .north := by
  have ok : checkNorth at15565824 784 = true := by decide +kernel
  unfold checkNorth at ok
  cases h : GuardedReplay.loop below grid6 rule 784 (MovingReplay.Cursor.start at15565824) with
  | none => simp [h] at ok
  | some b =>
    exact ⟨b,GuardedReplay.sound (cursor := MovingReplay.Cursor.start at15565824) h,
      of_decide_eq_true (by simpa only [h] using ok)⟩

theorem empty_before : zeroStrip (decode grid6 at15565824) (-176) 160 352 16 = true := by
  decide +kernel

theorem north_of {t : Nat} (seg : Segment grid6 rule initial at15565824 t) :
    (∀ i, i < (t+784) → (pos rule blank i).2 < 160) ∧
    pos rule blank (t+784) = (-22,160) ∧ dir rule blank (t+784) = .north := by
  have early : ∀ i, i ≤ t →
      (Replay.Frame.mk (-176) (-192) 352 352 4).Inside (pos rule blank i) := by
    apply (history_frame_iff mixed _ _).mpr
    rw [seg.from_blank.1]
    rintro z (rfl|rfl|nz)
    · decide
    · change (Replay.Frame.mk (-176) (-192) 352 352 4).Inside (-34,142)
      decide
    · have r := region nz
      have n := mt (zeroStrip_sound empty_before z) nz
      simp only [Replay.Frame.Inside]
      omega
  obtain ⟨b,guard,cell,heading⟩ := north_guard
  have whole : Segment grid6 rule initial b (t+784) := seg.append guard.segment
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases h : i < t
    · exact (early i (by omega)).2.2.2
    unfold pos
    rw [show i = t+(i-t) by omega,seg.resume]
    exact of_decide_eq_true (guard.inside (i-t) (by omega))
  · unfold pos
    rw [whole.from_blank.1]
    exact cell
  · unfold dir
    rw [whole.from_blank.1]
    exact heading

end AtlasFrontier.PilotSixteen
