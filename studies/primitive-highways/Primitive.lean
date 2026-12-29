module

public import Primitive.Spectrum
public import TurmiteInterop.RotationTest

/-! Apply the general theorem to the primitive LLR path, independently
of the direct cut calculation. Check the opposite case for binary ants. -/
@[expose] public section
set_option autoImplicit false
namespace Primitive.LLR
open TurmiteInterop TurmiteInterop.Itinerary

def plan : Plan ant blank where
  N := 38
  p := 18
  v := (-1,-1)
  valid := valid_blank ant
  positive := by decide
  moves := by decide
  tr := (path_cut 38).mpr (by decide)
  minimal := (position_class (s := blank) ⟨rfl,rfl⟩).1.2

theorem minimum {K : Nat} (late : 69 ≤ K) : plan.MinimumVisits K 1 := by
  constructor
  · intro t _ _ j hj
    obtain rfl : j = 0 := by omega
    exact first t rfl
  · let q := (K-69+17)/18
    have b : K ≤ 69+18*q ∧ 69+18*q < K+18 := by unfold q; omega
    refine ⟨69+18*q,b.1,b.2,fun u e => ?_⟩
    change X u = X (69+18*q) at e
    rw [hit,unique] at e
    change rank X (X (69+18*q)) u < 1
    rw [e,hit,fresh]; decide

theorem flexible {K : Nat} (late : 69 ≤ K) : plan.Flexible K :=
  (plan.rotation_iff (fun _ _ _ => rfl) (minimum late)).mpr (by decide)

/-- The general library independently recovers every multiple for LLR. -/
theorem via_general (m : Nat) (hm : 0 < m) :
    ∃ s, Valid ant s ∧ Follows ant blank s ∧ LeastLag (lags s) (18*m) := by
  obtain ⟨K,c⟩ := plan.clear_exists
  let J := max K 69
  have high : 69 ≤ J := Nat.le_max_right _ _
  have low : K ≤ J := Nat.le_max_left _ _
  have clear : plan.Clear J := ⟨Nat.lt_of_lt_of_le c.1 low,
    fun t ht => c.2 t (Nat.le_trans low ht)⟩
  exact plan.all_multiples (n := 2) rfl clear (flexible high) m hm

end Primitive.LLR

namespace Primitive.Binary
open TurmiteInterop TurmiteInterop.Itinerary

/-- Both chiralities, on every realized translating trajectory. -/
theorem rigid {w : Word} {s : State} (h : Plan w s)
    (binary : w.turns = [.left,.right] ∨ w.turns = [.right,.left]) (K : Nat) :
    ¬ h.Flexible K := by
  apply h.injective_rigid
  intro a b ha hb
  unfold letter
  rcases binary with e|e <;> rw [e] at ha hb ⊢ <;>
    change a < 2 at ha <;> change b < 2 at hb <;>
    have x : a = 0 ∨ a = 1 := by omega
  all_goals
    have y : b = 0 ∨ b = 1 := by omega
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> decide

end Primitive.Binary
