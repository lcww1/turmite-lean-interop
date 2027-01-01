import TurmiteInterop.CornerInterval

/-! One known departure and rank one certify the first visit.
This result uses true visit counts and is independent of the colour word. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

private theorem more (X : Nat → Cell) (z : Cell) {m n : Nat} (le : m ≤ n) :
    rank X z m ≤ rank X z n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

/-- There is a unique departure at the stated time before the checkpoint.
We keep the time zero case, where there is no previous position. -/
theorem one_departure {X : Nat → Cell} {z : Cell} {a c : Nat}
    (once : rank X z c = 1) (hit : X a = z) (early : a < c) (i : Nat) (hi : i < c) :
    X i = z ↔ i = a := by
  have bump (j : Nat) (atJ : X j = z) : rank X z (j+1) = rank X z j + 1 := by
    rw [rank,ite_eq_left atJ.symm]
  constructor
  · intro p
    have l := bump a hit
    have r := bump i p
    have u := more X z (show a+1 ≤ c by omega)
    have v := more X z (show i+1 ≤ c by omega)
    rcases Nat.lt_trichotomy i a with h|h|h
    · have := more X z (show i+1 ≤ a by omega)
      omega
    · exact h
    · have := more X z (show a+1 ≤ i by omega)
      omega
  · rintro rfl
    exact hit

theorem lifetime_one {w : Word} {sx sy : Bool} {z : Cell} {a c b : Nat}
    (once : rank (pos w blank) z c = 1) (hit : pos w blank a = z) (early : a < c)
    (later : Extreme sx sy (Reached w (b-1)) z)
    (loss : ¬ Extreme sx sy (Reached w b) z) (t : Nat) :
    Extreme sx sy (Reached w t) z ↔ a ≤ t ∧ t < b := by
  constructor
  · intro e
    obtain ⟨i,h,atI⟩ := e.1
    constructor
    · by_cases lt : t < a
      · have eq := (one_departure once hit early i (by omega)).mp atI
        omega
      · omega
    · exact Nat.lt_of_not_ge fun ge => loss (later.between e (by omega) ge)
  · rintro ⟨lo,hi⟩
    refine ⟨⟨a,lo,hit⟩,?_⟩
    rintro y ⟨j,hj,eq⟩
    exact later.2 y ⟨j,by omega,eq⟩

end AtlasFrontier.SwitchGuard.Row56
