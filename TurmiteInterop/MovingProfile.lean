module

public import TurmiteInterop.MovingReplay

/-!
# Counting active tiles in a replay

A block is a maximal run of consecutive departures in the same tile.
A nonempty segment starts cold, so the first departure starts one block.
The arrival after the final departure is excluded. This counts logical
changes of active tile, independently of how Lean evaluates the proof.
-/
@[expose] public section
namespace TurmiteInterop.MovingReplay
open SparseReplay
set_option autoImplicit false

def Cache.active : Cache → Option Nat
  | .cold _ => none
  | .hot _ i _ => some i

def begins (old : Option Nat) (i : Nat) : Nat :=
  if old = some i then 0 else 1

variable (f : Replay.Frame) (w : Word)

/-- Count blocks directly in the mathematical walk, using its unbounded tape. -/
def blocks : Nat → State → Option Nat → Nat
  | 0, _, _ => 0
  | n+1, s, old =>
    let key := tile f s.cell
    begins old key + blocks n (step w s) (some key)

/-- Instrument the actual cursor. The counter is separate from checkpoint checking. -/
def countLoads : Nat → Cursor → Option Nat
  | 0, _ => some 0
  | n+1, a =>
    let added := begins a.cache.active (tile f a.cell)
    (advance f w a).bind fun next => (countLoads n next).map (added + ·)

private theorem active_next {a b : Cursor} (h : advance f w a = some b) :
    b.cache.active = some (tile f a.cell) := by
  simp only [advance] at h
  split at h
  · cases h
    rfl
  · contradiction

/-- A successful count agrees with the mathematical walk even if the cursor
already has a pending write. Rejected steps give no count. -/
theorem countLoads_eq (n : Nat) (a : Cursor) :
    countLoads f w n a = (loop f w n a).map
      (fun _ => blocks f w n (SparseReplay.decode f a.save) a.cache.active) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [countLoads,loop]
    cases h : advance f w a with
    | none => simp
    | some b =>
      have sparse : SparseReplay.advance f w a.save = some b.save := by
        rw [← advance_eq,h]
        rfl
      have sem := (advance_sound f sparse).2
      simp only [Option.bind_some,ih,active_next f w h,blocks,sem]
      cases loop f w n b <;> rfl

/-- Count the tile loads of a cold, independently checked segment. -/
def loads (n : Nat) (a : Snapshot) : Option Nat := countLoads f w n (.start a)

theorem loads_eq (n : Nat) (a : Snapshot) :
    loads f w n a =
      (run f w n a).map (fun _ => blocks f w n (SparseReplay.decode f a) none) :=
  countLoads_eq f w n (.start a)

end TurmiteInterop.MovingReplay
