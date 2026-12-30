module

public import TurmiteInterop
public import TurmiteInterop.Replay
public import TurmiteInterop.SparseReplay
public import TurmiteInterop.ReplayTile
public import TurmiteInterop.MovingReplay
public import TurmiteInterop.MovingProfile
public import TurmiteInterop.PatchReplay
public import TurmiteInterop.TileSupport
public import TurmiteInterop.PatchDiff
public import TurmiteInterop.CheckpointPlanner
public import TurmiteInterop.LocalReplay
public import TurmiteInterop.TurnReplay
public import TurmiteInterop.SeedTransfer
public import TurmiteInterop.IntervalReplay
public import Tests.LocalReplay
public import Tests.IntervalReplay
public import Tests.SeedTransfer
@[expose] public section

/-! The blank RL and LR starts have opposite first landings.
The comparison below identifies the entire RL run with Steady.langton. -/
set_option autoImplicit false
open TurmiteInterop
namespace TurmiteInterop.Tests

def rl : Word := ⟨[.right,.left], by decide⟩
def lr : Word := ⟨[.left,.right], by decide⟩

example : pos rl blank 1 = (1,0) ∧ pos lr blank 1 = (-1,0) := by
  exact ⟨rfl,rfl⟩

theorem classic : machine rl 1 = Steady.langton := by
  have h : @right 1 rl = (fun a => a == 0) := by
    funext a
    revert a
    decide
  unfold machine Steady.langton
  rw [h]

theorem classic_run (t : Nat) :
    Steady.run Steady.langton Steady.white t = encode (walk rl blank t) 1 := by
  rw [← classic]
  exact run_eq rfl (valid_blank rl) t

theorem classic_least (p : Nat) :
    LeastLag (PosPeriod rl blank) p ↔ LeastLag (ObsPeriod Steady.langton Steady.white) p := by
  rw [← classic]
  exact least_period_iff rfl (valid_blank rl) paint_blank p

/-- A translated, south-facing start with a nonzero phase at the initial site. -/
def painted : State := ⟨(3,-5), .south, fun z => if z = (3,-5) then 1 else 0⟩

example : old rl painted 0 = 1 ∧ pos rl painted 1 = (4,-5) ∧
    ink rl painted 1 (3,-5) = 0 := by exact ⟨rfl,rfl,rfl⟩

theorem painted_run (t : Nat) :
    Steady.run (machine rl 1) (encode painted 1) t = encode (walk rl painted t) 1 := by
  apply run_eq rfl
  intro z
  simp [painted, rl]
  split <;> decide

example : old rl (seed rl (0,0) .north [((0,0), ⟨1,by decide⟩), ((0,0), ⟨0,by decide⟩)]) 0 = 1 := rfl
example : ¬ PosPeriod rl blank 0 := fun h => Nat.lt_irrefl 0 h.1

/-- A one-letter word has one phase and zero net displacement every four moves.
This gives an unconditional test of transfer, including the exclusion of zero drift. -/
def circle : Word := ⟨[.left], by decide⟩

theorem returns (k : Nat) : walk circle blank (4*k) = blank := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, walk, walk, walk, walk, ih]
    simp [step, State.read, circle, blank, Parity.turn, Parity.turnLeft, neighbour]

theorem circle_no_highway : ¬ Steady.Highway (machine circle 0) (encode blank 0) := by
  rw [← highway_iff (n := 0) rfl (valid_blank circle) paint_blank]
  rintro ⟨_,_,_,hp,hv,tr⟩
  obtain ⟨K,_,outside⟩ := avoids tr hp hv [(0,0)]
  apply outside (4*K) (by omega)
  rw [pos, returns]
  exact List.mem_cons_self

end TurmiteInterop.Tests
