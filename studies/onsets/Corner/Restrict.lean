module

public import Corner.Onset

@[expose] public section


/-! A northeast rectangle can be cropped down to the departure hull.
The new leading and forward cells have no writes in the base period. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

theorem crop {w : Word} {T p : Nat} {W U : Panel}
    (r : Rectangle w T p (1,1) W)
    (sub : ∀ z, U.Inside z → W.Inside z)
    (contains : ∀ j, j < p → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T p (1,1) U := by
  have fixed (z : Cell) (off : ¬ U.Inside z) (j : Nat) (hj : j ≤ p) :
      (orbit w (T+j)).symbols z = (orbit w T).symbols z := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have ne : z ≠ (orbit w (T+i)).cell := fun h => off (h.symm ▸ contains i hj)
      rw [Nat.add_succ,orbit,step]
      simpa only [ne,ite_false] using ih (by omega)
  have zero (z : Cell) (hz : U.Inside z) (fuel k : Nat)
      (far : W.west + W.width ≤ z.1 + k + fuel) (out : ¬ U.Inside (shift (1,1) k z)) :
      (orbit w T).symbols (shift (1,1) k z) = 0 := by
    induction fuel generalizing k with
    | zero =>
      apply r.ahead _ (sub _ hz)
      simp [Panel.Inside,shift]
      omega
    | succ n ih =>
      have off : ¬ U.Inside (shift (1,1) (k+1) z) := by
        simp [Panel.Inside,shift] at hz out ⊢
        omega
      have eq := (r.propagate_all 1 0 (by omega)).field _ ⟨z,k,sub _ hz,rfl⟩
      rw [Nat.mul_one,Nat.add_zero,Nat.add_zero,next_shift,fixed _ off p (by omega)] at eq
      exact eq.symm.trans (ih (k+1) (by omega) off)
  have ahead (z : Cell) (hz : U.Inside z) (k : Nat) :=
    zero z hz W.width k (by have := (sub _ hz).1; omega)
  refine ⟨r.positive,r.moves,contains,r.cell,r.heading,
    fun z hz hs => r.overlap z (sub _ hz) (sub _ hs),?_,ahead⟩
  intro z hz off
  have eq := (r.propagate_all 1 0 (by omega)).field z ⟨z,0,sub _ hz,by simp⟩
  rw [Nat.mul_one,Nat.add_zero,Nat.add_zero,fixed _ off p (by omega)] at eq
  exact eq.symm.trans (ahead z hz 1 off)

end AtlasFrontier.Rectangle
