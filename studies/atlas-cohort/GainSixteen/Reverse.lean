import TurmiteInterop.LocalReplay
import TurmiteInterop.Geometry

/-! A finite cyclic-word replay can also be used backwards. The terminal
pose and terminal phases on a footprint fix the initial pose and phases
there. No validity or support condition is imposed outside the footprint. -/
namespace AtlasFrontier.GainSixteen.Reverse
open TurmiteInterop TurmiteInterop.LocalReplay
set_option autoImplicit false

def Bounded (w : Word) (s : State) (sites : List Cell) (v : Cell) : Prop :=
  ∀ z ∈ sites, s.symbols (shift v z) < w.turns.length

variable {w : Word} {s t u : State} {n : Nat} {sites : List Cell} {v : Cell}

theorem Bounded.after (h : Bounded w s sites v) (k : Nat) :
    Bounded w (walk w s k) sites v := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro z hz
    change ink w s (k+1) (shift v z) < _
    rw [next_ink]
    split
    · exact Nat.mod_lt _ (List.length_pos_iff.mpr w.nonempty)
    · exact ih z hz

theorem previous_cell {x y : Cell} {d : Side} (h : neighbour x d = neighbour y d) : x = y := by
  cases d <;> simp [neighbour] at h <;> exact Prod.ext h.1 h.2

private theorem previous_turn {x y : Side} {r : Rotor} (h : Parity.turn r x = Parity.turn r y) :
    x = y := by cases r <;> cases x <;> cases y <;> first | rfl | contradiction

private theorem previous_phase {x y m : Nat} (hx : x < m) (hy : y < m)
    (h : (x+1)%m = (y+1)%m) : x = y := by
  rcases Nat.eq_or_lt_of_le (show x+1 ≤ m from hx) with a|a <;>
    rcases Nat.eq_or_lt_of_le (show y+1 ≤ m from hy) with b|b
  · omega
  · rw [a,Nat.mod_self,Nat.mod_eq_of_lt b] at h
    omega
  · rw [b,Nat.mod_self,Nat.mod_eq_of_lt a] at h
    omega
  · rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at h
    omega

theorem one_step (mem : s.cell ∈ sites) (hs : Bounded w s sites (0,0))
    (hu : Bounded w u sites v) (h : Match (step w s) (step w u) sites v) :
    Match s u sites v := by
  have cell : u.cell = shift v s.cell := by
    have eq := h.cell
    change neighbour u.cell (step w u).heading = shift v (neighbour s.cell (step w s).heading) at eq
    rw [h.heading,← shift_neighbour] at eq
    exact previous_cell eq
  have read : u.read = s.read := by
    have left := hu s.cell mem
    rw [← cell] at left
    have right := hs s.cell mem
    simp [shift] at right
    refine previous_phase left right ?_
    have eq := h.phases _ mem
    rw [← cell] at eq
    simpa only [step,ite_true] using eq
  refine ⟨cell,?_,?_⟩
  · have eq := h.heading
    simp only [step,read] at eq
    exact previous_turn eq
  intro z hz
  by_cases atHead : z = s.cell
  · rw [atHead,← cell]; exact read
  have away : shift v z ≠ u.cell := fun he => atHead (shift_injective v (he.trans cell))
  simpa only [step,ite_eq_right away,ite_eq_right atHead] using h.phases z hz

/-- Reverse a matched run without performing an inverse simulation. -/
theorem pullback (covered : ∀ i, i < n → pos w s i ∈ sites)
    (hs : Bounded w s sites (0,0)) (hu : Bounded w u sites v)
    (last : Match (walk w s n) (walk w u n) sites v) : Match s u sites v := by
  induction n with
  | zero => exact last
  | succ k ih =>
    exact ih (fun i hi => covered i (by omega))
      (one_step (covered k (by omega)) (hs.after k) (hu.after k) last)

/-- With the two local range bounds, the forward splicing lemma is reversible. -/
theorem match_iff (proof : Certificate w s t n sites)
    (hs : Bounded w s sites (0,0)) (hu : Bounded w u sites v) :
    Match s u sites v ↔ Match t (walk w u n) sites v := by
  constructor
  · intro h
    rw [proof.transport h]
    exact ⟨rfl,rfl,fun z mem => splice_inside t u mem⟩
  intro last
  rw [← proof.destination] at last
  exact pullback proof.covered hs hu last

end AtlasFrontier.GainSixteen.Reverse
