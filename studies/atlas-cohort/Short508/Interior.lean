import Short25.Single

/-! A unique paired slide inside the period is compatible with a
changing final slide. Account for that change before inferring uniqueness. -/
namespace AtlasFrontier.Short508
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
variable {r : Record} {f : Nat → Panel}

/-- If a known wrap leaves a deficit of one, witnessing a single interior
pair determines the entire paired-slide profile. -/
theorem one_pair {i : Nat} (last : Matches r) (deficit : r.c.boxes + wrap r + 1 = r.c.cap)
    (early : i < r.c.lag-1) (pair : Paired r i) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = 1 ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = 1 ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔ j = i) := by
  have w := last f h
  have bound := h.balance
  have first := pair f h
  have inc := Short25.grows (r:=r) (f:=f) (show i+1 ≤ r.c.lag-1 by omega)
  rw [doubles,first] at inc
  have le := Short25.grows (r:=r) (f:=f) (show r.c.lag-1 ≤ r.c.lag by omega)
  refine ⟨w,by omega,by omega,fun j hj => ⟨fun other => ?_,by rintro rfl; exact first⟩⟩
  by_cases strict : j < i
  · exact (Short25.no_pair (r:=r) (show doubles r.c.word r.c.obs r.c.lag f i = 0 by omega)
      strict other).elim
  by_cases later : i < j
  · have low := Short25.grows (r:=r) (f:=f) (show i+1 ≤ j by omega)
    have high := Short25.grows (r:=r) (f:=f) (show j+1 ≤ r.c.lag by omega)
    rw [doubles,first] at low
    rw [doubles,other] at high
    omega
  omega

end AtlasFrontier.Short508
