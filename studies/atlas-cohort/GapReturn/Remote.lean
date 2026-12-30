import LastFailure.Many

/-! The positive copies in a ray test cannot in general be dropped.
This uses the earlier fixed-lag family, a different mark from the
horizontal family used to prove unbounded return in the lag variable. -/
namespace AtlasFrontier.LastFailure.GapReturn
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier FinalR.LLR
set_option autoImplicit false

/-- Far-away marks invalidate an otherwise successful panel even when the
entire observation stream and all colours in an arbitrarily large half-plane
agree at all times. Both starts bracketing the failed interval still pass. -/
theorem remote (N : Nat) :
    ∃ n, N < n ∧
      (∀ t, (Seed.seeded n t).observe = (track t).observe) ∧
      (∀ t (z : Cell), -2-(N:Int) ≤ z.1 →
        (Seed.seeded n t).symbols z = (track t).symbols z) ∧
      (∃ W, Test (Seed.seeded n) 69 18 (-1,-1) W) ∧
      (∃ W, Test (Seed.seeded n) 74 18 (-1,-1) W) ∧
      ∀ t, 70 ≤ t → t < 74 →
        Good band.word t 18 (-1,-1) ∧ ¬ ∃ W, Test (Seed.seeded n) t 18 (-1,-1) W := by
  let n := N+2
  have pos : 0 < n := by unfold n; omega
  refine ⟨n,by unfold n;omega,Seed.unchanged n pos,?_,?_,?_,?_⟩
  · intro t z east
    have ne : z ≠ Seed.dot n := by
      intro eq
      rw [eq] at east
      simp only [Seed.dot,n] at east
      omega
    rw [Seed.state n pos]
    simp only [paint,ne,ite_false]
  · exact (Seed.gaps n pos 12 1 (by decide)).mpr (by omega)
  · exact (Seed.gaps n pos 17 1 (by decide)).mpr (by omega)
  intro t lo hi
  refine ⟨(rectangles t 18 (-1,-1)).mpr ⟨⟨1,by decide,rfl,rfl⟩,Or.inl (by omega)⟩,?_⟩
  have g := Seed.gaps n pos (t-57) 1 (by omega)
  rw [show 39+(t-57)+18*1 = t by omega] at g
  exact fun cert => g.mp cert ⟨by omega,by omega,by omega⟩

end AtlasFrontier.LastFailure.GapReturn
