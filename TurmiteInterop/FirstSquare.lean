module

public import TurmiteInterop.ExtremeVisits

/-! Every mixed word attains the upper bound on all four sides at once. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

namespace FirstChange

variable {w : Word} {k : Nat}

def edge (w : Word) : Int := if letter w 0 = .left then -1 else 1

def square (w : Word) (n : Nat) : State :=
  ⟨(0,0),.north,fun z =>
    if (z.1 = 0 ∨ z.1 = edge w) ∧ (z.2 = 0 ∨ z.2 = -1) then n else 0⟩

private theorem lap {n : Nat} (h : letter w n = letter w 0)
    (lt : n+1 < w.turns.length) :
    step w (step w (step w (step w (square w n)))) = square w (n+1) := by
  cases e : letter w 0 <;> have turn := h.trans e <;>
    unfold letter at turn e <;>
    simp [step,square,edge,State.read,letter,e,turn,Parity.turn,Parity.turnLeft,
      Parity.turnRight,TurmiteInterop.neighbour,Nat.mod_eq_of_lt lt] <;>
    funext z <;> simp [Prod.ext_iff] <;>
    repeat' first | omega | split

theorem at_lap (c : FirstChange w k) {n : Nat} (le : n ≤ k) :
    walk w blank (4*n) = square w n := by
  induction n with
  | zero =>
    simp [square,blank,walk]
  | succ n ih =>
    rw [Nat.mul_succ,walk,walk,walk,walk,ih (by omega)]
    exact lap (c.first n le) (Nat.lt_of_le_of_lt le c.lt)

/-- All four inequalities are sharp at the same time. Even the corner
currently occupied by the ant has k completed departures. -/
theorem sharp (c : FirstChange w k) (sx sy : Bool) :
    ∃ z, Extreme sx sy (Reached w (4*k)) z ∧ rank (pos w blank) z (4*k) = k := by
  have hk : k ≠ 0 := fun eq => c.change (eq ▸ rfl)
  let z : Cell :=
    (if (edge w = 1 ↔ sx = true) then edge w else 0, if sy then 0 else -1)
  have endpt := c.at_lap (Nat.le_refl k)
  have phase : (square w k).symbols z = k := by
    unfold z square edge
    cases letter w 0 <;> cases sx <;> cases sy <;> simp
  have ext : Extreme sx sy (Visible (walk w blank (4*k))) z := by
    rw [endpt]
    refine ⟨Or.inr (Or.inr (by rw [phase]; exact hk)),?_⟩
    rintro ⟨a,b⟩ vis dom
    have box : (a = 0 ∨ a = edge w) ∧ (b = 0 ∨ b = -1) := by
      simp only [Visible,square,Prod.mk.injEq] at vis
      split at vis <;> simp only [ne_eq,not_true_eq_false,or_false,or_self] at vis <;> grind
    change Beyond sx sy z (a,b) at dom
    unfold z edge at dom ⊢; unfold edge at box
    cases turn : letter w 0 <;> cases sx <;> cases sy <;>
      simp [turn,Beyond,orient,Prod.ext_iff] at box dom ⊢ <;> omega
  refine ⟨z,(extreme_iff c.mixed _ sx sy z).mpr ext,(c.exact ext).1.trans ?_⟩
  unfold ink
  rw [endpt]
  exact phase

end FirstChange
end TurmiteInterop.Itinerary.Corner
