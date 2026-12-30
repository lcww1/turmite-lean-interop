import Short25.Single

/-! Two distinct interior pairs account for a whole deficit of two.
No endpoint calculation is then needed for the final slide. -/
namespace AtlasFrontier.Short16
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
variable {r : Record} {f : Nat → Panel}

private theorem rise {a b : Nat} (lt : a < b)
    (pair : joint r.c.word r.c.lag (r.c.obs+a) (f a) (f (a+1)) = 1) :
    doubles r.c.word r.c.obs r.c.lag f a + 1 ≤ doubles r.c.word r.c.obs r.c.lag f b := by
  have h := Short25.grows (r := r) (f := f) (show a+1 ≤ b by omega)
  rw [doubles,pair] at h
  exact h

theorem two {i k : Nat} (deficit : r.c.boxes + 2 = r.c.cap)
    (ordered : i < k) (early : k < r.c.lag-1) (a : Paired r i) (b : Paired r k)
    (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = 0 ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = 2 ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = 2 ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔ j = i ∨ j = k) := by
  have x := a f h
  have y := b f h
  have left := rise (r:=r) ordered x
  have right := rise (r:=r) early y
  have last := Short25.grows (r:=r) (f:=f) (show r.c.lag-1 ≤ r.c.lag by omega)
  have bound := h.balance
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j hj
  constructor
  · intro other
    by_cases lt : j < i
    · have := rise (r:=r) lt other
      omega
    by_cases gt : k < j
    · have one := rise (r:=r) gt y
      have two := rise (r:=r) hj other
      omega
    by_cases mid : i < j ∧ j < k
    · have one := rise (r:=r) mid.1 x
      have two := rise (r:=r) mid.2 other
      omega
    omega
  · rintro (rfl|rfl)
    · exact x
    · exact y

end AtlasFrontier.Short16
