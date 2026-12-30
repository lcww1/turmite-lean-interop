module

public import Corner.Onset
public import Twelve.Comparison
public import Twelve.Persistence
public import Twelve.Delay

@[expose] public section


/-! Finite evidence for three distinct onsets, for any drift. Clocks count
completed moves, so the observation uses the phase before the write. -/

namespace AtlasFrontier.Translation
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Comparison (mismatch)
set_option autoImplicit false

variable {w : Word} {d : Cell} {p : Nat}

abbrev Positions (w : Word) (d : Cell) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).cell = shift d 1 (orbit w t).cell

abbrev Poses (w : Word) (d : Cell) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).cell = shift d 1 (orbit w t).cell ∧
    (orbit w (t+p)).heading = (orbit w t).heading

abbrev Events (w : Word) (d : Cell) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).observe = translate d 1 (orbit w t).observe

private theorem face (t : Nat) :
    (orbit w (t+1)).heading = Parity.turn (relativeTurn w t) (orbit w t).heading := rfl

private theorem inject {a b : Rotor} {d : Side} (h : Parity.turn a d = Parity.turn b d) :
    a = b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

private theorem project {x y : State}
    (h : y.observe = translate d 1 x.observe) :
    (y.cell = shift d 1 x.cell ∧ y.heading = x.heading) ∧ y.read = x.read :=
  ⟨⟨congrArg Reading.cell h,congrArg Reading.heading h⟩,congrArg Reading.symbol h⟩

/-- A finite bridge between pose agreement and full observation agreement. -/
structure Gap (w : Word) (d : Cell) (p A B : Nat) (bad : Nat → Option (Nat × Nat)) : Prop where
  strict : A+1 < B
  before : (orbit w (A-1+p)).cell ≠ shift d 1 (orbit w (A-1)).cell
  aligned : (orbit w (A+p)).cell = shift d 1 (orbit w A).cell
  opposite : (orbit w (A+p)).heading ≠ (orbit w A).heading
  different : relativeTurn w (A+p) ≠ relativeTurn w A
  bridge : ∀ t, A+1 ≤ t → t < B →
    (orbit w (t+p)).cell = shift d 1 (orbit w t).cell ∧
    (orbit w (t+p)).heading = (orbit w t).heading ∧
    mismatch (orbit w t).read (orbit w (t+p)).read = bad t
  final : bad (B-1) ≠ none
  clear : ∀ t, B ≤ t → bad t = none
  events : Events w d p B

namespace Gap
variable {A B : Nat} {bad : Nat → Option (Nat × Nat)}

theorem paired_reads (g : Gap w d p A B bad) (t : Nat) (ht : A+1 ≤ t) :
    mismatch (orbit w t).read (orbit w (t+p)).read = bad t := by
  by_cases early : t < B
  · exact (g.bridge t ht early).2.2
  have same := (project (g.events t (by omega))).2
  rw [same,mismatch,ite_eq_left rfl,g.clear t (by omega)]

theorem poses_iff (g : Gap w d p A B bad) (T : Nat) : Poses w d p T ↔ A+1 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ A
    · exact False.elim (g.opposite (h A early).2)
    omega
  · intro start t ht
    by_cases early : t < B
    · have e := g.bridge t (by omega) early
      exact ⟨e.1,e.2.1⟩
    exact (project (g.events t (by omega))).1

theorem positions_iff (g : Gap w d p A B bad) (T : Nat) : Positions w d p T ↔ A ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ A-1
    · exact False.elim (g.before (h _ early))
    omega
  · intro start t ht
    by_cases early : t = A
    · subst t
      exact g.aligned
    exact ((g.poses_iff (A+1)).mpr (by omega) t (by omega)).1

theorem turns_iff (g : Gap w d p A B bad) (T : Nat) :
    (∀ t, T ≤ t → relativeTurn w (t+p) = relativeTurn w t) ↔ A+1 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ A
    · exact False.elim (g.different (h A early))
    omega
  · intro h t ht
    have pose := (g.poses_iff T).mpr h
    have eq := (pose (t+1) (by omega)).2
    rw [show t+1+p = (t+p)+1 by omega,face (t+p),face t,(pose t ht).2] at eq
    exact inject eq

theorem events_iff (g : Gap w d p A B bad) (T : Nat) : Events w d p T ↔ B ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ B-1
    · have same := (project (h _ early)).2
      have strict := g.strict
      have badAt := g.paired_reads (B-1) (by omega)
      rw [same,mismatch,ite_eq_left rfl] at badAt
      exact False.elim (g.final badAt.symm)
    omega
  · exact fun h t ht => g.events t (by omega)
end Gap

end AtlasFrontier.Translation
