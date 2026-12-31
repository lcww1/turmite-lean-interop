import PilotTwentyFour.Plans
import PilotTwentyFour.Block17383424
import PilotTwentyFour.Block18513920
import Mega
import TurmiteInterop.GuardedReplay

/-! Recover two earlier obstructions without a second long replay.
An empty strip and the earlier mixed-word theorem settle all clocks
up to a saved tape. A short guard then establishes the exact landing. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

def beforeEast (z : Cell) := decide (z.1 < 160)
def beforeSouth (z : Cell) := decide (-176 ≤ z.2)

def guardTest (allow : Cell → Bool) (a : Snapshot) (n : Nat) (z : Cell) (d : Side) : Bool :=
  match GuardedReplay.loop allow grid1 rule n (MovingReplay.Cursor.start a) with
  | none => false
  | some b => decide (b.cell = z ∧ b.heading = d)

theorem guard_sound {a : Snapshot} {t n : Nat} {z : Cell} {d : Side} {allow : Cell → Bool}
    (seg : Segment grid1 rule initial a t)
    (early : ∀ i, i < t → allow (pos rule blank i) = true)
    (test : guardTest allow a n z d = true) :
    (∀ i, i < t+n → allow (pos rule blank i) = true) ∧ Hit rule (t+n) z d := by
  unfold guardTest at test
  cases h : GuardedReplay.loop allow grid1 rule n (MovingReplay.Cursor.start a) with
  | none => simp [h] at test
  | some b =>
    have guard : GuardedReplay.Guarded allow grid1 rule a b n :=
      GuardedReplay.sound (cursor := MovingReplay.Cursor.start a) h
    have info : b.cell = z ∧ b.heading = d := of_decide_eq_true (by simpa only [h] using test)
    refine ⟨?_,hit_of (seg.append guard.segment) info.1 info.2⟩
    intro i hi
    by_cases lt : i < t
    · exact early i lt
    unfold pos
    rw [show i = t+(i-t) by omega,seg.resume]
    exact guard.inside (i-t) (by omega)

theorem mixed : ∃ i, i < rule.turns.length ∧ letter rule 0 ≠ letter rule i :=
  ⟨2,by decide,by decide⟩

theorem region {s : Snapshot} {z : Cell} (nz : (decode grid1 s).symbols z ≠ 0) :
    -192 ≤ z.1 ∧ z.1 < 176 ∧ -192 ≤ z.2 ∧ z.2 < 176 := by
  have h : grid1.Inside z := by
    by_cases hi : grid1.Inside z
    · exact hi
    · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,hi]))
  exact h

theorem east_strip : zeroStrip (decode grid1 at17370112) 160 (-192) 16 368 = true := by
  decide +kernel

theorem south_strip : zeroStrip (decode grid1 at18503680) (-192) (-192) 368 16 = true := by
  decide +kernel

theorem east_earlier {t : Nat} (seg : Segment grid1 rule initial at17370112 t) :
    ∀ i, i < t → beforeEast (pos rule blank i) = true := by
  have old : ∀ i, i ≤ t → (Replay.Frame.mk (-192) (-192) 352 368 4).Inside
      (pos rule blank i) := by
    apply (PilotSixteen.history_frame_iff mixed _ _).mpr
    rw [seg.from_blank.1]
    rintro z (rfl|rfl|nz)
    · decide
    · change (Replay.Frame.mk (-192) (-192) 352 368 4).Inside (148,90)
      decide
    · have r := region nz
      have n := mt (zeroStrip_sound east_strip z) nz
      simp only [Replay.Frame.Inside]
      omega
  exact fun i hi => decide_eq_true (old i (by omega)).2.1

theorem south_earlier {t : Nat} (seg : Segment grid1 rule initial at18503680 t) :
    ∀ i, i < t → beforeSouth (pos rule blank i) = true := by
  have old : ∀ i, i ≤ t → (Replay.Frame.mk (-192) (-176) 368 352 4).Inside
      (pos rule blank i) := by
    apply (PilotSixteen.history_frame_iff mixed _ _).mpr
    rw [seg.from_blank.1]
    rintro z (rfl|rfl|nz)
    · decide
    · change (Replay.Frame.mk (-192) (-176) 368 352 4).Inside (56,-172)
      decide
    · have r := region nz
      have n := mt (zeroStrip_sound south_strip z) nz
      simp only [Replay.Frame.Inside]
      omega
  exact fun i hi => decide_eq_true (old i (by omega)).2.2.1

theorem east_guard : guardTest beforeEast at17370112 895 (160,-13) .east = true := by
  decide +kernel

theorem south_guard : guardTest beforeSouth at18503680 230 (51,-177) .south = true := by
  decide +kernel

end AtlasFrontier.PilotTwentyFour
