import GainEight.Criterion
import GainForty.Relocate

/-! A guard changes exactly which departures are admissible. It cannot
change the final sparse encoding on an admitted path. The same result
makes the one-tile test complete within any sufficient storage frame. -/
namespace AtlasFrontier.GainForty
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

namespace Guard
open GainEight
variable {w : Word} {f : Replay.Frame} {allow : Cell → Bool} {n : Nat}

private theorem shift (w : Word) (s : State) (i : Nat) :
    walk w s (i+1) = walk w (step w s) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step w) ih

/-- Removing a guard that the walk satisfies preserves the entire result,
including a possible failure of the underlying sparse checker. -/
theorem erase {c : MovingReplay.Cursor}
    (ok : ∀ i, i < n → allow (pos w (decode f c.save) i) = true) :
    GuardedReplay.loop allow f w n c = MovingReplay.loop f w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have first : allow c.cell = true := ok 0 (by omega)
    rw [GuardedReplay.loop,MovingReplay.loop,ite_eq_left first]
    cases h : MovingReplay.advance f w c with
    | none => rfl
    | some d =>
      have tick : advance f w c.save = some d.save := by
        rw [← MovingReplay.advance_eq,h]
        rfl
      apply ih (c := d)
      intro i hi
      rw [← (advance_sound f tick).2,pos,← shift]
      exact ok (i+1) (by omega)

/-- Any word and any initial snapshot. Capacity concerns the written
phases. The landing at n need satisfy neither spatial predicate. -/
theorem success_iff {a : Snapshot} :
    (∃ b, GuardedReplay.loop allow f w n (MovingReplay.Cursor.start a) = some b) ↔
    Space w f (decode f a) n ∧ Capacity w (decode f a) f.bits n ∧
      ∀ i, i < n → allow (pos w (decode f a) i) = true := by
  constructor
  · rintro ⟨b,h⟩
    have safe := (GuardedReplay.sound h).inside
    rw [erase safe] at h
    obtain ⟨fit,room⟩ := moving_iff.mp (show ∃ b, MovingReplay.run f w n a = some b from ⟨b,h⟩)
    exact ⟨fit,room,safe⟩
  rintro ⟨fit,room,safe⟩
  rw [erase (c := MovingReplay.Cursor.start a) safe]
  exact moving_iff.mpr ⟨fit,room⟩

end Guard

namespace Relocate
open GainTwentyFour GainTwentyFour.Columns GainThirtyTwo

theorem fast_exact {f : Replay.Frame} (one : Projection.Single f) (width : f.bits = 3)
    (a : Snapshot) (n : Nat) (valid : Valid w (decode f a)) :
    fast f a n = true ↔ GainEight.Space w f (decode f a) n ∧ Permitted (decode f a) n ∧
      (Projection.view (walk w (decode f a) n)).accepts = true := by
  unfold fast
  have room : GainEight.Capacity w (decode f a) f.bits n :=
    GainEight.alphabet_bound (by rw [width]; decide)
  cases h : GuardedReplay.loop allow f w n (MovingReplay.Cursor.start a) with
  | none =>
    have blocked : ¬ (GainEight.Space w f (decode f a) n ∧ Permitted (decode f a) n) := by
      rintro ⟨fit,safe⟩
      obtain ⟨b,ok⟩ := (Guard.success_iff (a := a) (allow := allow)).mpr ⟨fit,room,safe⟩
      rw [h] at ok
      contradiction
    exact ⟨by simp,fun ⟨fit,safe,_⟩ => (blocked ⟨fit,safe⟩).elim⟩
  | some b =>
    have run : GuardedReplay.Guarded allow f w a b n := GuardedReplay.sound h
    have later := valid_walk valid n
    rw [run.segment.destination] at later
    have fit : GainEight.Space w f (decode f a) n := run.segment.bounded
    have safe : Permitted (decode f a) n := run.inside
    rw [and_iff_right fit,and_iff_right safe,run.segment.destination]
    exact check_iff one width b later

end Relocate

end AtlasFrontier.GainForty
