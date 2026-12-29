import Corner.Onset
import Twelve.Comparison
import Twelve.Persistence
import Twelve.Delay

/-! The same finite evidence suffices for both words. Clocks count
completed moves, so the observation uses the phase before the write. -/

namespace AtlasFrontier.Pair
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Comparison (mismatch)
set_option autoImplicit false

variable {w : Word} {p : Nat}

abbrev Positions (w : Word) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).cell = shift (1,1) 1 (orbit w t).cell

abbrev Poses (w : Word) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).cell = shift (1,1) 1 (orbit w t).cell ∧
    (orbit w (t+p)).heading = (orbit w t).heading

abbrev Events (w : Word) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).observe = translate (1,1) 1 (orbit w t).observe

private theorem face (t : Nat) :
    (orbit w (t+1)).heading = Parity.turn (relativeTurn w t) (orbit w t).heading := rfl

private theorem inject {a b : Rotor} {d : Side} (h : Parity.turn a d = Parity.turn b d) :
    a = b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

private theorem project {x y : State}
    (h : y.observe = translate (1,1) 1 x.observe) :
    (y.cell = shift (1,1) 1 x.cell ∧ y.heading = x.heading) ∧ y.read = x.read :=
  ⟨⟨congrArg Reading.cell h,congrArg Reading.heading h⟩,congrArg Reading.symbol h⟩

/-- A finite bridge between pose agreement and full observation agreement. -/
structure Gap (w : Word) (p A B : Nat) (bad : Nat → Option (Nat × Nat)) : Prop where
  strict : A+1 < B
  before : (orbit w (A-1+p)).cell ≠ shift (1,1) 1 (orbit w (A-1)).cell
  aligned : (orbit w (A+p)).cell = shift (1,1) 1 (orbit w A).cell
  opposite : (orbit w (A+p)).heading ≠ (orbit w A).heading
  different : relativeTurn w (A+p) ≠ relativeTurn w A
  bridge : ∀ t, A+1 ≤ t → t < B →
    (orbit w (t+p)).cell = shift (1,1) 1 (orbit w t).cell ∧
    (orbit w (t+p)).heading = (orbit w t).heading ∧
    mismatch (orbit w t).read (orbit w (t+p)).read = bad t
  final : bad (B-1) ≠ none
  clear : ∀ t, B ≤ t → bad t = none
  events : Events w p B

namespace Gap
variable {A B : Nat} {bad : Nat → Option (Nat × Nat)}

theorem paired_reads (g : Gap w p A B bad) (t : Nat) (ht : A+1 ≤ t) :
    mismatch (orbit w t).read (orbit w (t+p)).read = bad t := by
  by_cases early : t < B
  · exact (g.bridge t ht early).2.2
  have same := (project (g.events t (by omega))).2
  rw [same,mismatch,ite_eq_left rfl,g.clear t (by omega)]

theorem poses_iff (g : Gap w p A B bad) (T : Nat) : Poses w p T ↔ A+1 ≤ T := by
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

theorem positions_iff (g : Gap w p A B bad) (T : Nat) : Positions w p T ↔ A ≤ T := by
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

theorem turns_iff (g : Gap w p A B bad) (T : Nat) :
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

theorem events_iff (g : Gap w p A B bad) (T : Nat) : Events w p T ↔ B ≤ T := by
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

/-- Recover the whole departure box from three checked panel visits. -/
theorem minimum_box {b : Zone} {T : Nat} {a z : Packed} {W : Panel} {x y h : Int}
    (entry : b.Entry a (orbit b.word T)) (ok : b.replay p a = some z)
    (r : Rectangle b.word T p b.drift W)
    (west : (x,h) ∈ departures b p a)
    (south : (x+1,y) ∈ departures b p a)
    (ne : (x+3,y+6) ∈ departures b p a) :
    (∀ c, Panel.Inside ⟨x,y,4,7⟩ c → W.Inside c) ∧ 28 ≤ W.width * W.height := by
  have inside : ∀ c ∈ departures b p a, W.Inside c := by
    rw [departures_eq entry ok]
    intro c mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    rw [run_orbit]
    exact r.inside j (List.mem_range.mp hj)
  have left := inside _ west
  have lo := inside _ south
  have hi := inside _ ne
  simp only [Panel.Inside] at left lo hi
  constructor
  · intro c hc
    simp only [Panel.Inside] at hc ⊢
    omega
  · exact Nat.mul_le_mul (show 4 ≤ W.width by omega) (show 7 ≤ W.height by omega)

/-- One extra row and one extra column contain the next copy. -/
theorem room (tight : Rectangle w 259 p (1,1) ⟨2,-1,4,7⟩) :
    ∀ i, i < p → Panel.Inside ⟨2,-1,5,8⟩ (shift (1,1) 1 (orbit w (259+i)).cell) := by
  intro i hi
  have inside := tight.inside i hi
  simp only [Panel.Inside,shift] at inside ⊢
  omega

end AtlasFrontier.Pair
