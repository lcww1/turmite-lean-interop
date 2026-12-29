module

public import TurmiteLean.Highways.Memory.Common
public import TurmiteInterop.Bridge
@[expose] public section

/-!
An adapter from the *original* TurmiteLean types to the scoped Interop package.
The only changes are the names of the four headings and two turn constructors.
Coordinates, initial phase, all tape entries and physical time are unchanged.
-/
set_option autoImplicit false
namespace PowerTransfer
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory

def rotor : Rotor → TurmiteInterop.Rotor
  | .left => .left
  | .right => .right

def side : Side → TurmiteInterop.Side
  | .north => .north
  | .east => .east
  | .south => .south
  | .west => .west

def word (w : Word) : TurmiteInterop.Word :=
  ⟨w.turns.map rotor, by simpa using w.nonempty⟩

def state (s : State) : TurmiteInterop.State := ⟨s.cell, side s.heading, s.symbols⟩

variable {w : Word} {s : State}

theorem valid (h : Valid w s) : TurmiteInterop.Valid (word w) (state s) := by
  intro z
  simpa [word, state] using h z

theorem finite (h : Painted s) : TurmiteInterop.Painted (state s) := h

private theorem letter_eq (w : Word) (a : Nat) :
    TurmiteInterop.letter (word w) a = rotor (letter w a) := by
  simp only [TurmiteInterop.letter, word, letter, List.getElem?_map]
  cases w.turns[a]? <;> rfl

private theorem turn (a : Rotor) (d : Side) :
    TurmiteInterop.Parity.turn (rotor a) (side d) = side (Parity.turn a d) := by
  cases a <;> cases d <;> rfl

private theorem move (z : Cell) (d : Side) :
    TurmiteInterop.neighbour z (side d) = neighbour z d := by cases d <;> rfl

/-- Time-preserving, pointwise tape equality, even before imposing validity. -/
theorem step_eq (w : Word) (s : State) :
    TurmiteInterop.step (word w) (state s) = state (step w s) := by
  have len : (word w).turns.length = w.turns.length := List.length_map rotor
  have read : (state s).read = s.read := rfl
  have inst := letter_eq w s.read
  unfold TurmiteInterop.letter letter at inst
  unfold TurmiteInterop.step step
  simp only [read, inst, len, show (state s).heading = side s.heading from rfl, turn, move]
  rfl

theorem walk_eq (w : Word) (s : State) (t : Nat) :
    TurmiteInterop.walk (word w) (state s) t = state (walk w s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk, TurmiteInterop.walk, ih, step_eq]

theorem position (w : Word) (s : State) :
    TurmiteInterop.pos (word w) (state s) = pos w s := by
  funext t
  exact congrArg TurmiteInterop.State.cell (walk_eq w s t)

/-- The interop machine uses an alphabet of size n+1. -/
def lastPhase (w : Word) := w.turns.length - 1

theorem alphabet (w : Word) : (word w).turns.length = lastPhase w + 1 := by
  have h := List.length_pos_iff.mpr w.nonempty
  simp only [word, List.length_map, lastPhase]
  omega

abbrev controller (w : Word) := TurmiteInterop.machine (word w) (lastPhase w)
abbrev start (w : Word) (s : State) := TurmiteInterop.encode (state s) (lastPhase w)

/-- Actual finite-control read before the write at departure t. -/
noncomputable def machineRead (w : Word) (s : State) (t : Nat) : Nat :=
  (TurmiteInterop.Steady.run (controller w) (start w s) t).read.val

theorem machineRead_eq (ok : Valid w s) (t : Nat) :
    machineRead w s t = old w s t := by
  unfold machineRead controller start
  rw [TurmiteInterop.run_eq (alphabet w) (valid ok), walk_eq,
      TurmiteInterop.reading (alphabet w) (valid (valid_walk ok t))]
  rfl

/-- Eventually repeat the full state, old phase and translated head position.
The tape left behind need not repeat. -/
abbrev observed (w : Word) (s : State) (p : Nat) (v : Cell) :=
  TurmiteInterop.Observed (controller w) (start w s) p (TurmiteInterop.point v)

abbrev lags (w : Word) (s : State) :=
  TurmiteInterop.ObsPeriod (controller w) (start w s)

/-- Use the published equivalence. The two onset times are quantified separately. -/
theorem transfer (ok : Valid w s) (paint : Painted s) {p : Nat} {v : Cell}
    (hp : 0 < p) (hv : v ≠ (0,0)) :
    (∃ N, Translates w s N p v) ↔ observed w s p v := by
  have h := TurmiteInterop.fixed_period_iff (alphabet w) (valid ok) (finite paint) hp hv
  unfold TurmiteInterop.Translates at h
  rw [position] at h
  exact h

def positional (w : Word) (s : State) (p : Nat) : Prop :=
  0 < p ∧ ∃ v : Cell, v ≠ (0,0) ∧ ∃ N, Translates w s N p v

theorem periods (ok : Valid w s) (paint : Painted s) :
    positional w s = lags w s := by
  have h := TurmiteInterop.period_sets (alphabet w) (valid ok) (finite paint)
  unfold TurmiteInterop.PosPeriod TurmiteInterop.Translates at h
  rw [position] at h
  exact h

theorem least (ok : Valid w s) (paint : Painted s) (p : Nat) :
    TurmiteInterop.LeastLag (positional w s) p ↔ TurmiteInterop.LeastLag (lags w s) p := by
  have h := TurmiteInterop.least_period_iff (alphabet w) (valid ok) (finite paint) p
  unfold TurmiteInterop.PosPeriod TurmiteInterop.Translates at h
  rw [position] at h
  exact h

end PowerTransfer
