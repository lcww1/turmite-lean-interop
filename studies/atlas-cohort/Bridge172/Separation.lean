import TurmiteInterop.Corner

/-! How to prove the first clear cut of a translating path using a corner.
Only the board after the early departures, one shared cell, and a single
translated block of future departures need inspection. -/

namespace AtlasFrontier
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

/-- Suppose a mixed word translates from N. At N+p+1 the endpoint is
outside a closed corner, and every site in the corner has symbol zero.
If one full block starting at L+1 stays in that corner and translation
preserves it, then a shared site at time L proves sharpness. -/
theorem first_clear_of_corner {sx sy : Bool} {R : Cell → Prop}
    {w : Word} {N p L : Nat} {v : Cell}
    (tr : Translates w blank N p v) (hp : 0 < p) (lo : N ≤ L)
    (corner : Corner.Closed sx sy R)
    (mixed : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (start : ¬R (0,0)) (stop : ¬R (pos w blank (N+p+1)))
    (zero : ∀ z, R z → ink w blank (N+p+1) z = 0)
    (common : ∃ u, u ≤ N+p ∧ pos w blank u = pos w blank L)
    (block : ∀ i, i < p → R (pos w blank (L+1+i)))
    (stable : ∀ z, R z → R (shift v z)) (K : Nat) :
    (N < K ∧ ∀ t, K ≤ t → ∀ u, u ≤ N+p → pos w blank u ≠ pos w blank t) ↔ L+1 ≤ K := by
  constructor
  · rintro ⟨_,sep⟩
    obtain ⟨u,hu,same⟩ := common
    exact Nat.le_of_not_lt fun lt => sep L (by omega) u hu same
  · intro hk
    have away := corner.untouched mixed start stop zero
    have late (t : Nat) (ht : L+1 ≤ t) : R (pos w blank t) := by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases small : t < L+1+p
        · rw [show t = L+1+(t-(L+1)) by omega]
          exact block _ (by omega)
        rw [show t = t-p+p by omega,tr _ (by omega)]
        exact stable _ (ih (t-p) (by omega) (by omega))
    exact ⟨by omega,fun t ht u hu same =>
      away u (by omega) (same.symm ▸ late t (by omega))⟩

end AtlasFrontier
