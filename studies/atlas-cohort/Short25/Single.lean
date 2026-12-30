import Short38.Pair

/-! An interior pair uses one unit of the deficit in the run bound.
If the deficit is only one, no other pair or wrap change is possible.
The result applies to any record with certified windows. -/
namespace AtlasFrontier.Short25
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
variable {r : Record} {f : Nat → Panel}

theorem grows {a b : Nat} (le : a ≤ b) :
    doubles r.c.word r.c.obs r.c.lag f a ≤ doubles r.c.word r.c.obs r.c.lag f b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [doubles]; omega

private theorem rise {a b : Nat} (lt : a < b)
    (pair : joint r.c.word r.c.lag (r.c.obs+a) (f a) (f (a+1)) = 1) :
    doubles r.c.word r.c.obs r.c.lag f a + 1 ≤ doubles r.c.word r.c.obs r.c.lag f b := by
  have h := grows (r := r) (f := f) (show a+1 ≤ b by omega)
  rw [doubles,pair] at h
  exact h

theorem single {i : Nat} (deficit : r.c.boxes + 1 = r.c.cap)
    (early : i < r.c.lag-1) (pair : Paired r i) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = 0 ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = 1 ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = 1 ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔ j = i) := by
  have first := pair f h
  have inc := rise (r:=r) early first
  have last := grows (r:=r) (f:=f) (show r.c.lag-1 ≤ r.c.lag by omega)
  have bound := h.balance
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j hj
  constructor
  · intro other
    by_cases le : j < i
    · have := rise (r:=r) le other
      omega
    by_cases lt : i < j
    · have one := rise (r:=r) lt first
      have two := rise (r:=r) hj other
      omega
    omega
  · rintro rfl; exact first

theorem no_pair {n : Nat} (zero : doubles r.c.word r.c.obs r.c.lag f n = 0) {j : Nat}
    (hj : j < n) : ¬ joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 := by
  intro pair
  have := rise (r:=r) hj pair
  omega

end AtlasFrontier.Short25
