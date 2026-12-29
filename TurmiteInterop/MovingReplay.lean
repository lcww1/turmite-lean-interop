module

public import TurmiteInterop.SparseReplay

/-!
# Segmented replay with one active tile

The active window is a single 16 × 16 tile aligned to the frame origin.
Departures within it update a packed natural number. On a departure in
another tile the previous tile is written back to the trie before loading
the new tile. The same write-back occurs at every successful endpoint.

`run_eq` proves equality with sparse replay on all inputs, including
failures and noncanonical starting boards. The public checkpoint format
and segment composition theorems are those of `SparseReplay`.
-/
@[expose] public section
namespace TurmiteInterop.MovingReplay
open SparseReplay
set_option autoImplicit false

/- Overwriting a tile twice gives the same exact trie as the last write
alone. The argument follows one path and needs no pruning assumption on
the initial board or on any untouched subtree. -/
private theorem here_compact (v : Nat) (l r : Board) :
    (Board.compact v l r).here = v := by
  cases v <;> cases l <;> cases r <;> rfl

private theorem child_compact (v : Nat) (l r : Board) (d : Bool) :
    (Board.compact v l r).child d = if d then r else l := by
  cases v <;> cases l <;> cases r <;> cases d <;> rfl

theorem overwrite (b : Board) (i x y : Nat) :
    (b.write i x).write i y = b.write i y := by
  unfold Board.write
  induction Board.address i generalizing b with
  | nil => simp [Board.set,child_compact]
  | cons d ds ih =>
    cases d <;> simp [Board.set,child_compact,here_compact,ih]

/-- The backing trie of a hot cache can contain a stale value at `key`.
The active value always takes precedence, including when it is zero. -/
inductive Cache where
  | cold (backing : Board)
  | hot (backing : Board) (key value : Nat)

namespace Cache

def flush : Cache → Board
  | .cold b => b
  | .hot b i v => b.write i v

/-- The backing trie and the current packed value for the requested key. -/
def load (c : Cache) (i : Nat) : Board × Nat :=
  match c with
  | .cold b => (b,b.lookup i)
  | .hot b j v =>
    if i = j then (b,v)
    else
      let saved := b.write j v
      (saved,saved.lookup i)

theorem load_read (c : Cache) (i : Nat) :
    (c.load i).2 = c.flush.lookup i := by
  cases c with
  | cold => rfl
  | hot b j v => by_cases h : i = j <;> simp [load,flush,h,Board.lookup_write]

theorem load_write (c : Cache) (i v : Nat) :
    (c.load i).1.write i v = c.flush.write i v := by
  cases c with
  | cold => rfl
  | hot b j x => by_cases h : i = j <;> simp [load,flush,h,overwrite]

end Cache

structure Cursor where
  cell : Cell
  heading : Side
  cache : Cache

def Cursor.start (a : Snapshot) : Cursor := ⟨a.cell,a.heading,.cold a.board⟩

def Cursor.save (a : Cursor) : Snapshot := ⟨a.cell,a.heading,a.cache.flush⟩

variable (f : Replay.Frame) (w : Word)

/-- Test the global frame on each departure, including a partial edge tile.
The final move may leave the frame. -/
def advance (a : Cursor) : Option Cursor :=
  let i := tile f a.cell
  let j := slot f a.cell
  let t := a.cache.load i
  let old := f.digit t.2 j
  let v := (old+1) % w.turns.length
  if f.Inside a.cell ∧ v < 2^f.bits then
    let h := Parity.turn (letter w old) a.heading
    some ⟨neighbour a.cell h,h,.hot t.1 i (f.put t.2 j v)⟩
  else none

/-- Saving after a single cached step agrees with stepping the fully
materialized snapshot, including rejection of an invalid departure. -/
theorem advance_eq (a : Cursor) :
    (advance f w a).map Cursor.save = SparseReplay.advance f w a.save := by
  by_cases h : f.Inside a.cell
  · simp only [advance,SparseReplay.advance,Cursor.save,SparseReplay.read,h,ite_true,true_and,
      Cache.load_read,SparseReplay.put]
    split <;> simp [Cursor.save,Cache.flush,Cache.load_write]
  · simp [advance,SparseReplay.advance,Cursor.save,h]

def loop : Nat → Cursor → Option Snapshot
  | 0, a => some a.save
  | n+1, a => (advance f w a).bind (loop n)

theorem loop_eq (n : Nat) (a : Cursor) :
    loop f w n a = SparseReplay.run f w n a.save := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [loop,SparseReplay.run,← advance_eq]
    cases advance f w a with
    | none => rfl
    | some next => exact ih next

/-- Begin with no pending write and flush the final tile before returning. -/
def run (n : Nat) (a : Snapshot) : Option Snapshot :=
  loop f w n (Cursor.start a)

theorem run_eq (n : Nat) (a : Snapshot) :
    run f w n a = SparseReplay.run f w n a :=
  loop_eq f w n (Cursor.start a)

/-- Compare every bit of the saved trie as well as position and heading. -/
def check (a : Snapshot) (n : Nat) (b : Snapshot) : Bool :=
  decide (run f w n a = some b)

theorem check_eq (a : Snapshot) (n : Nat) (b : Snapshot) :
    check f w a n b = SparseReplay.check f w a n b := by
  rw [check,run_eq,SparseReplay.check]

variable {f w} {a b : Snapshot} {n : Nat}

/-- Use `SparseReplay.Segment.append` to combine independent checks. -/
theorem certify (ok : check f w a n b = true) : Segment f w a b n :=
  SparseReplay.certify ((check_eq f w a n b).symm.trans ok)

end TurmiteInterop.MovingReplay
