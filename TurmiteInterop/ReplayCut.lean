module

public import TurmiteInterop.MovingReplay

/-!
# Recovering a partial checkpoint

A verified segment can be cut at any move, including zero and the
endpoint. When the frame has enough bits for the word, the moving
interpreter succeeds exactly as long as every departure is inside the
frame. No margin for the final arrival is needed.

The two resulting segments use the given endpoints. They assert equality
of decoded states, so no canonical encoding assumption is necessary.
-/

@[expose] public section
namespace TurmiteInterop.ReplayCut
open SparseReplay
set_option autoImplicit false

variable {f : Replay.Frame} {w : Word} {a b : Snapshot} {n t : Nat}

private theorem walk_add (w : Word) (s : State) (m k : Nat) :
    walk w (walk w s m) k = walk w s (m+k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step w) ih

/-- A frame with room for every phase rejects exactly the prefixes that
attempt a write outside it. This also holds for an arbitrary starting trie. -/
theorem succeeds_iff (room : w.turns.length ≤ 2^f.bits) :
    (MovingReplay.run f w n a).isSome = true ↔
      ∀ i, i < n → f.Inside (pos w (SparseReplay.decode f a) i) := by
  rw [MovingReplay.run_eq]
  constructor
  · intro ok
    obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
    exact (run_sound h).bounded
  induction n generalizing a with
  | zero => intro; rfl
  | succ n ih =>
    intro bounded
    have inside : f.Inside a.cell := bounded 0 (by omega)
    have small : (read f a.board a.cell+1) % w.turns.length < 2^f.bits :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (List.length_pos_iff.mpr w.nonempty)) room
    obtain ⟨next,h⟩ : ∃ s, advance f w a = some s := by
      simp [advance,inside,small]
    rw [run,h,Option.bind_some]
    apply ih
    intro i hi
    have good := bounded (1+i) (by omega)
    unfold pos at *
    rw [← walk_add] at good
    rwa [← (advance_sound f h).2]

/-- A previously verified segment supplies all the bounds needed to
evaluate a shorter interval in the same frame. -/
theorem available (proof : Segment f w a b n) (room : w.turns.length ≤ 2^f.bits)
    (le : t ≤ n) : (MovingReplay.run f w t a).isSome = true :=
  (succeeds_iff room).mpr (fun i hi => proof.bounded i (Nat.lt_of_lt_of_le hi le))

/-- Compute the actual intermediate checkpoint with no default value. -/
def checkpoint (proof : Segment f w a b n) (room : w.turns.length ≤ 2^f.bits)
    (le : t ≤ n) : Snapshot :=
  (MovingReplay.run f w t a).get (available proof room le)

/-- Any verified prefix can be removed, even when its endpoint uses a
different representation of the same tape. -/
theorem suffix {c : Snapshot} (proof : Segment f w a b n) (le : t ≤ n)
    (prefixProof : Segment f w a c t) : Segment f w c b (n-t) := by
  refine ⟨?_,?_⟩
  · rw [← prefixProof.destination,walk_add,Nat.add_sub_of_le le]
    exact proof.destination
  intro i lt
  rw [pos,← prefixProof.destination,walk_add]
  exact proof.bounded _ (by omega)

/-- Split a segment at a clock relative to its start. No new endpoint
hypothesis is needed, and either piece may have length zero. -/
theorem cut (proof : Segment f w a b n) (room : w.turns.length ≤ 2^f.bits)
    (le : t ≤ n) :
    let c := checkpoint proof room le
    MovingReplay.run f w t a = some c ∧
    Segment f w a c t ∧ Segment f w c b (n-t) := by
  have got : MovingReplay.run f w t a = some (checkpoint proof room le) :=
    (Option.some_get (available proof room le)).symm
  have early := got
  rw [MovingReplay.run_eq] at early
  exact ⟨got,run_sound early,suffix proof le (run_sound early)⟩

end TurmiteInterop.ReplayCut
