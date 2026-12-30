import TurmiteInterop.MovingReplay
import Balance.Encode

/-! Exact acceptance of sparse replay. A bit budget is constrained by
the values actually written, even if the word has more phases. -/
namespace AtlasFrontier.GainEight
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- The new phase written at departure i. -/
def deposit (w : Word) (s : State) (i : Nat) := (old w s i + 1) % w.turns.length

def Space (w : Word) (f : Replay.Frame) (s : State) (n : Nat) :=
  ∀ i, i < n → f.Inside (pos w s i)

def Capacity (w : Word) (s : State) (bits n : Nat) :=
  ∀ i, i < n → deposit w s i < 2^bits

variable {w : Word} {s : State} {n : Nat} {f : Replay.Frame} {a : Snapshot}

private theorem shift_walk (w : Word) (s : State) (i : Nat) :
    walk w s (i+1) = walk w (step w s) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step w) ih

private theorem one_more :
    (Space w f s (n+1) ∧ Capacity w s f.bits (n+1)) ↔
    (f.Inside s.cell ∧ (s.read+1)%w.turns.length < 2^f.bits) ∧
    (Space w f (step w s) n ∧ Capacity w (step w s) f.bits n) := by
  constructor
  · rintro ⟨bound,size⟩
    refine ⟨⟨bound 0 (by omega),size 0 (by omega)⟩,?_,?_⟩
    · intro i hi
      rw [pos,← shift_walk]
      exact bound _ (by omega)
    · intro i hi
      rw [deposit,old,← shift_walk]
      exact size _ (by omega)
  · rintro ⟨⟨inside,small⟩,bound,size⟩
    constructor
    · rintro (_|i) hi
      · exact inside
      rw [pos,shift_walk]
      exact bound _ (by omega)
    · rintro (_|i) hi
      · exact small
      rw [deposit,old,shift_walk]
      exact size _ (by omega)

/-- Complete decision criterion for a sparse execution from any snapshot.
Every departure, including the last write, must pass both tests.
The final landing can be outside. -/
theorem run_iff :
    (∃ b, SparseReplay.run f w n a = some b) ↔
    Space w f (decode f a) n ∧ Capacity w (decode f a) f.bits n := by
  induction n generalizing a with
  | zero => simp [SparseReplay.run,Space,Capacity]
  | succ n ih =>
    rw [SparseReplay.run,one_more]
    have possible : (∃ b, advance f w a = some b) ↔
        f.Inside (decode f a).cell ∧ ((decode f a).read+1)%w.turns.length < 2^f.bits := by
      simp only [advance,SparseReplay.decode,State.read]
      split <;> rename_i yes <;> simp [yes]
    cases h : advance f w a with
    | none =>
      rw [h] at possible
      rw [← possible]
      simp
    | some b =>
      have first := possible.mp ⟨b,h⟩
      rw [and_iff_right first,(advance_sound f h).2]
      exact ih

/-- The cached checker accepts exactly the same trajectories. -/
theorem moving_iff :
    (∃ b, MovingReplay.run f w n a = some b) ↔
    Space w f (decode f a) n ∧ Capacity w (decode f a) f.bits n := by
  rw [MovingReplay.run_eq,run_iff]

/-- Equivalently, a bounded walk must have a lossless encoding at
every intermediate clock. A compact final state alone is insufficient. -/
theorem states_iff :
    (∃ b, SparseReplay.run f w n a = some b) ↔
    Space w f (decode f a) n ∧ ∀ t, t ≤ n →
      ∃ b, walk w (decode f a) t = decode f b := by
  rw [run_iff]
  constructor
  · rintro ⟨space,size⟩
    refine ⟨space,fun t le => ?_⟩
    have fits : Space w f (decode f a) t := fun i hi => space i (by omega)
    obtain ⟨b,h⟩ := run_iff.mpr ⟨fits,fun i hi => size i (by omega)⟩
    exact ⟨b,(run_sound h).destination⟩
  · rintro ⟨space,states⟩
    refine ⟨space,fun i hi => ?_⟩
    obtain ⟨b,eq⟩ := states (i+1) hi
    have readback : (walk w (decode f a) (i+1)).symbols (pos w (decode f a) i) =
        deposit w (decode f a) i := by simp [walk,step,pos,deposit,old]
    rw [← readback,eq]
    exact (Balance.fits_decode f b).2 _

/-- If the budget covers the alphabet, there is no separate width obstruction. -/
theorem alphabet_bound {k : Nat} (fits : w.turns.length ≤ 2^k) :
    Capacity w s k n := by
  have pos : 0 < w.turns.length := List.length_pos_iff.mpr w.nonempty
  exact fun _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) fits

end AtlasFrontier.GainEight
