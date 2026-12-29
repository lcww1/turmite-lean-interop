import TurmiteInterop.MovingProfile

/-! The logical cost of a cold restart in a fixed frame.
The two adjoining departures may be on either side of a tile edge. -/
namespace TurmiteInterop.MovingReplay
open SparseReplay (tile Snapshot)
set_option autoImplicit false

variable (f : Replay.Frame) (w : Word)

/-- Restart between departures m and m+1. There is an extra load exactly
when uninterrupted replay would still have the next tile active. -/
def restartCost (s : State) (m : Nat) : Nat :=
  if tile f (pos w s m) = tile f (pos w s (m+1)) then 1 else 0

private theorem next_walk (s : State) (m : Nat) :
    walk w (step w s) m = walk w s (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (step w) ih

private theorem uninterrupted (s : State) (m n : Nat) (old : Option Nat) :
    blocks f w (m+1+n) s old = blocks f w (m+1) s old +
      blocks f w n (walk w s (m+1)) (some (tile f (pos w s m))) := by
  induction m generalizing s old with
  | zero => rw [Nat.add_comm 1 n]; simp [blocks,pos,walk]
  | succ m ih =>
    rw [Nat.succ_add,blocks,blocks.eq_2 f w s old (m+1)]
    dsimp only
    rw [ih]
    simp only [pos, next_walk, Nat.add_assoc]

/-- Two cold segments compared with one uninterrupted walk. Both lengths
are positive. The argument applies to arbitrary initial states. -/
theorem blocks_split (s : State) (m n : Nat) :
    blocks f w (m+1) s none + blocks f w (n+1) (walk w s (m+1)) none =
      blocks f w (m+1+(n+1)) s none + restartCost f w s m := by
  rw [uninterrupted]
  simp only [blocks.eq_2 f w (walk w s (m+1)) _ n]
  simp only [begins, restartCost, pos, reduceCtorEq, Option.some.injEq, ite_false]
  split <;> omega

private theorem continue_run {a b : Snapshot} {m : Nat} (n : Nat)
    (head : run f w m a = some b) : run f w (m+n) a = run f w n b := by
  simp only [run_eq] at *
  induction m generalizing a with
  | zero =>
    simp [SparseReplay.run] at head
    simp [head]
  | succ m ih =>
    rw [Nat.succ_add,SparseReplay.run]
    rw [SparseReplay.run] at head
    cases h : SparseReplay.advance f w a with
    | none => simp [h] at head
    | some c => exact ih (by simpa [h] using head)

/-- A successful first part lets us compare the two instrumented replays.
A failure in the second part gives none on both sides. -/
theorem loads_split {a b : Snapshot} {m : Nat} (n : Nat)
    (head : run f w (m+1) a = some b) :
    ((loads f w (m+1) a).bind fun x => (loads f w (n+1) b).map (x + ·)) =
      (loads f w (m+1+(n+1)) a).map (· + restartCost f w (SparseReplay.decode f a) m) := by
  have dest := (SparseReplay.run_sound ((run_eq f w _ _).symm.trans head)).destination
  rw [loads_eq,head,loads_eq,loads_eq,continue_run f w (n+1) head]
  cases run f w (n+1) b with
  | none => rfl
  | some c =>
    exact congrArg some (by rw [← dest]; exact blocks_split f w _ m n)

/-- Independent cold starts on k adjacent intervals of length d. -/
def intervalBlocks (d : Nat) : Nat → State → Nat
  | 0, _ => 0
  | k+1, s =>
    blocks f w d s none + intervalBlocks d k (walk w s d)

/-- Sum of the restart costs at the boundaries removed by pairing
consecutive equal intervals. Use a positive interval length d. -/
def pairSavings (d : Nat) : Nat → State → Nat
  | 0, _ => 0
  | k+1, s =>
    restartCost f w s (d-1) + pairSavings d k (walk w s (d+d))

theorem pairSavings_le (d k : Nat) (s : State) : pairSavings f w d k s ≤ k := by
  induction k generalizing s with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [pairSavings]
    have tail := ih (walk w s (d+d))
    unfold restartCost
    split <;> omega

private theorem walk_twice (s : State) (d n : Nat) :
    walk w (walk w s d) n = walk w s (d+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step w) ih

/-- Doubling the spacing in a fixed frame saves at most one logical load
per omitted checkpoint and exactly the sum of the individual savings. -/
theorem blocks_double (d k : Nat) (s : State) (hd : 0 < d) :
    intervalBlocks f w d (2*k) s =
      intervalBlocks f w (d+d) k s + pairSavings f w d k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.mul_succ,intervalBlocks,intervalBlocks,intervalBlocks,pairSavings,
          walk_twice,ih]
      have splitCost := blocks_split f w s d d
      simp only [Nat.add_sub_cancel]
      omega

end TurmiteInterop.MovingReplay
