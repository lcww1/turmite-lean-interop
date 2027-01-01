import GainFinish.History
import GainTwentyFour.Clocks

/-! Returning from seeded approaches to the actual blank word. The
right-to-left direction for rectangles applies to every positive
multiple of the least lag. -/
namespace AtlasFrontier.GainFinish
open TurmiteInterop GainTwentyFour GainTwentyFour.Columns
open TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure
open LastFailure.LLRRLLR (band)
set_option autoImplicit false
attribute [local irreducible] walk orbit

/-- Every allowed multiple has the same rectangle threshold. -/
theorem rectangles_of (clocks : Short62.Proved GainOnly.claim)
    (reached : walk w blank 80669013 = Supplied.proposed)
    (t p : Nat) (d : Cell) :
    Good band.word t p d ↔ 80669123 ≤ t ∧ Allowed 204 (-2,2) p d := by
  constructor
  · rintro ⟨W,r⟩
    exact ⟨(clocks.any_rectangle t).mp ⟨p,d,W,r⟩,
      ((clocks.observations r.positive).mp r.readings).2⟩
  rintro ⟨lo,m,hm,rfl,rfl⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 80669013 ≤ t)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨W,r⟩ := (Supplied.candidate_ok.spectrum Supplied.finite j (204*(k+1))
    (Itinerary.scale band.drift (k+1))).mpr ⟨by omega,k,rfl,rfl⟩
  refine ⟨W,(SeedRectangle.blank_iff ..).mp ?_⟩
  change SeedRectangle w blank (80669013+j) _ _ W
  rw [SeedRectangle.resume,reached]
  exact r

/-- The actual probe class specifies the entire future observation
sequence. A different successful class cannot do so. -/
theorem representative_of {s : TurmiteInterop.State} (reached : s = Supplied.proposed) (n : Fin 729) :
    Represents s n ↔ n = 364 := by
  subst s
  obtain ⟨m,_,unique⟩ := Supplied.candidate_ok.representative
  exact ⟨fun pass => (unique n pass).trans (unique 364 Supplied.trace).symm,
    fun eq => eq.symm ▸ Supplied.trace⟩

end AtlasFrontier.GainFinish
