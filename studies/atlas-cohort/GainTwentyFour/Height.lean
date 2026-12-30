import GainSixteen.OneCell

/-! A single earlier vertical coordinate can decide the side of the
one-cell fork. This argument requires no clear-region hypothesis. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536

private theorem pair (z : Cell) (d : Side) (r : Rotor) :
    let q := neighbour (neighbour z d) (Parity.turn r d)
    q.2 = z.2 + 1 ∨ q.2 = z.2 - 1 := by
  cases d <;> cases r <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Each pair of moves has exactly one vertical step, for every turn word. -/
theorem vertical (v : Word) (s : State) (t k : Nat) :
    (pos v s t).2 - (k:Int) ≤ (pos v s (t+2*k)).2 ∧
    (pos v s (t+2*k)).2 ≤ (pos v s t).2 + (k:Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := pair (pos v s (t+2*k)) (dir v s (t+2*k+1))
      (letter v (old v s (t+2*k+1)))
    rw [show t+2*(k+1) = t+2*k+1+1 by omega,next_pos,next_pos, next_dir v s (t+2*k+1)]
    dsimp only at h
    omega

attribute [local irreducible] walk TurmiteLean.Highways.orbit
open GainSixteen

/-- With arrival known, an earlier vertical coordinate above the lower
branch's reach forces all four onset claims. Below the higher branch's
reach it refutes them. The intermediate range is left open. -/
theorem height_fork {t k : Nat} (hit : Arrival (t+2*k+2+50)) :
    (93 + (k:Int) < (Ray.state t).cell.2 → Short62.Proved (claimAt (t+2*k))) ∧
    ((Ray.state t).cell.2 < 95 - (k:Int) → ¬ Short62.Proved (claimAt (t+2*k))) := by
  have span := vertical (ant band) blank t k
  change (Ray.state t).cell.2 - (k:Int) ≤ (Ray.state (t+2*k)).cell.2 ∧
    (Ray.state (t+2*k)).cell.2 ≤ (Ray.state t).cell.2 + (k:Int) at span
  rw [Ray.state_orbit (t+2*k)] at span
  simp only [PowerTransfer.state] at span
  rw [proved_iff hit]
  rcases fork hit with ⟨yes,_,loc⟩|⟨no,_,loc⟩
  · rw [loc] at span
    exact ⟨fun _ => yes,fun _ => by omega⟩
  rw [loc] at span
  exact ⟨fun _ => by omega,fun _ => no⟩

theorem above {t : Nat} (hit : Arrival (t+62)) (high : 98 < (Ray.state t).cell.2) :
    Short62.Proved (claimAt (t+10)) := by
  rw [show t+62=t+2*5+2+50 by omega] at hit
  exact (height_fork (k := 5) hit).1 high

end AtlasFrontier.GainTwentyFour
