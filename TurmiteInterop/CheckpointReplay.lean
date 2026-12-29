module

public import TurmiteInterop.PatchDiff

/-!
# Mixing relative and full checkpoints

A full checkpoint resets the expression for the current board. A relative
checkpoint keeps the previous board and replaces only changed tile values.
Every boundary receives an exact replay check, including the full ones.
The same checked prefix can be used with different continuations.
-/
@[expose] public section
namespace TurmiteInterop.CheckpointReplay
open SparseReplay
set_option autoImplicit false

inductive Checkpoint where
  | full (state : Snapshot)
  | patch (delta : PatchReplay.Patch)
  deriving Repr

def nextState (a : Snapshot) : Checkpoint → Snapshot
  | .full b => b
  | .patch p => PatchReplay.apply a p

def finish (a : Snapshot) : List Checkpoint → Snapshot
  | [] => a
  | c::cs => finish (nextState a c) cs

def check (f : Replay.Frame) (w : Word) (a : Snapshot) (stride : Nat) : Checkpoint → Bool
  | .full b => MovingReplay.check f w a stride b
  | .patch p => PatchReplay.check f w a stride p

def chain (f : Replay.Frame) (w : Word) (a : Snapshot) (stride : Nat) : List Checkpoint → Bool
  | [] => true
  | c::cs => check f w a stride c && chain f w (nextState a c) stride cs

/-- Bound successive patch expressions, including any trailing run.
A full endpoint starts the next run with the entire budget. -/
def bounded (limit remaining : Nat) : List Checkpoint → Bool
  | [] => true
  | .full _ :: cs => bounded limit limit cs
  | .patch _ :: cs => decide (0 < remaining) && bounded limit (remaining-1) cs

variable {f : Replay.Frame} {w : Word} {a b : Snapshot} {stride m : Nat}
  {c : Checkpoint} {cs : List Checkpoint}

theorem certify (ok : check f w a stride c = true) :
    Segment f w a (nextState a c) stride := by
  cases c with
  | full => exact MovingReplay.certify ok
  | patch => exact PatchReplay.certify ok

theorem chain_sound (ok : chain f w a stride cs = true) :
    Segment f w a (finish a cs) (stride * cs.length) := by
  induction cs generalizing a with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,finish]
    exact ⟨rfl,fun _ hi => by omega⟩
  | cons c cs ih =>
    rw [chain,Bool.and_eq_true_iff] at ok
    rw [finish,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (certify ok.1).append (ih ok.2)

/-- A previously proved segment is enough. Only the new checkpoints
and their verification are needed beyond the prefix proof. -/
theorem resume (prefixProof : Segment f w a b m) (ok : chain f w b stride cs = true) :
    Segment f w a (finish b cs) (m + stride * cs.length) :=
  prefixProof.append (chain_sound ok)

theorem finish_append (a : Snapshot) (xs ys : List Checkpoint) :
    finish a (xs ++ ys) = finish (finish a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih => exact ih (nextState a c)

theorem chain_append (f : Replay.Frame) (w : Word) (a : Snapshot) (stride : Nat)
    (xs ys : List Checkpoint) :
    chain f w a stride (xs ++ ys) =
      (chain f w a stride xs && chain f w (finish a xs) stride ys) := by
  induction xs generalizing a with
  | nil => simp [chain,finish]
  | cons c xs ih => simp only [List.cons_append,chain,finish,ih,Bool.and_assoc]

/-- Select a full checkpoint on true, otherwise construct the canonical patch. -/
def encode (a : Snapshot) : List (Bool × Snapshot) → List Checkpoint
  | [] => []
  | (keep,b)::xs =>
    (if keep then Checkpoint.full b else .patch (PatchReplay.diff a b)) :: encode b xs

def fullList (xs : List (Bool × Snapshot)) := xs.map fun x => Checkpoint.full x.2

theorem length_encode (a : Snapshot) (xs : List (Bool × Snapshot)) :
    (encode a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => cases x; simp [encode,ih]

/-- Any placement of full checkpoints gives the same rejection or
acceptance and the same exact final board on pruned snapshots. -/
theorem encode_eq (f : Replay.Frame) (w : Word) (stride : Nat)
    (xs : List (Bool × Snapshot)) (start : a.board.Pruned)
    (clean : ∀ x ∈ xs, x.2.board.Pruned) :
    chain f w a stride (encode a xs) = chain f w a stride (fullList xs) ∧
    finish a (encode a xs) = finish a (fullList xs) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨keep,b⟩ := x
    have hb : b.board.Pruned := clean (keep,b) (by simp)
    obtain ⟨same,last⟩ := ih hb (fun y hy => clean y (List.mem_cons_of_mem _ hy))
    unfold fullList at same last
    cases keep <;>
      simp [encode,fullList,chain,finish,check,nextState,PatchReplay.apply_diff start hb,
        PatchReplay.check_diff f w stride start hb,same,last]

end TurmiteInterop.CheckpointReplay
