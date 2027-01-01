import Short3000.Marks
import Short3000.LLRLRRLRLLLRR

/-! Lag 224 is permanently available after the first success.
Longer lags can still have three separate interruptions. -/
namespace AtlasFrontier.Short3000.LLRLRRLRLLLRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay Short62
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 256000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem exterior : axis.Exterior band.word 2855905 broad marks := by
  apply Diagonal.from_replay (P := ⟨-63,101,206,20⟩) seg2855905 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
    Bool.false_eq_true,ite_false,ite_true,Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 2855905 252 224 marks plan := by
  have tail : axis.Tail band.word 2855905 (2855905+252) 224 := by
    apply Diagonal.certified (a:=axis) (wait:=252) conflicts traced proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
      Panel.Inside,Diagonal.d,broad,shift,Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 2855905 224 axis.d :=
    ⟨proved.positive,proved.moves,(boundary.onsets proved.events).2.2,
      fun hq e => proved.classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary traced _ (by decide +kernel)
  exact fun S h => (proved.any_rectangle S).mp h

def Pass (m S : Nat) := Good band.word S (224*m) (scale (2,2) m)

/-- Offsets are measured from the observational onset. -/
theorem schedule (i m : Nat) (hm : 0 < m) :
    Pass m (2855905+i) ↔ 2409 ≤ i ∨ m ≤ ceiling i := by
  rw [← cutoff _ _ hm]
  exact solver.table (K:=11) hm (covered hm) (by decide +kernel) i

/-- Complete test, including the physical displacement and lags
which are not multiples of the least period. -/
theorem spectrum (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 2856157 ≤ S ∧ 0 < q ∧ 224 ∣ q ∧ v = scale (2,2) (q/224) ∧
      (2858314 ≤ S ∨ q/224 ≤ ceiling (S-2855905)) := by
  constructor
  · intro yes
    have lo : 2856157 ≤ S := (proved.any_rectangle S).mp ⟨q,v,yes⟩
    have spec := (solver.all S q v).mp yes
    have eq := Nat.mul_div_cancel' spec.2.2.1
    have hm : 0 < q/224 := by omega
    refine ⟨lo,spec.2.1,spec.2.2.1,spec.2.2.2.1,?_⟩
    have ok : Pass (q/224) (2855905+(S-2855905)) := by
      change Good band.word _ _ (scale axis.d _)
      rwa [Nat.add_sub_of_le spec.1,eq,← spec.2.2.2.1]
    have := (schedule _ _ hm).mp ok
    omega
  rintro ⟨lo,hq,div,rfl,bound⟩
  have eq := Nat.mul_div_cancel' div
  have ok := (schedule (S-2855905) (q/224) (by omega)).mpr (by omega)
  unfold Pass at ok
  rwa [eq,Nat.add_sub_of_le (show 2855905 ≤ S by omega)] at ok

/-- Downward closure for this walk holds even without divisibility. -/
theorem downward {m n S : Nat} (hn : 0 < n) (le : n ≤ m) (yes : Pass m S) : Pass n S := by
  have lo : 2856157 ≤ S := (proved.any_rectangle S).mp ⟨_,_,yes⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2855905 ≤ S by omega)
  exact (schedule _ _ hn).mpr (((schedule i m (by omega)).mp yes).imp_right
    (fun h => Nat.le_trans le h))

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 2858314 ≤ S := by
  constructor
  · intro good
    have lo : 2856157 ≤ S := (proved.any_rectangle S).mp ⟨_,_,good 27 (by decide)⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2855905 ≤ S by omega)
    have := (schedule i 27 (by decide)).mp (good _ (by decide))
    have := bounded i
    omega
  · intro lo m hm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2855905 ≤ S by omega)
    exact (schedule i m hm).mpr (Or.inl (by omega))

theorem nineteen (i : Nat) :
    Pass 19 (2855905+i) ↔
      252 ≤ i ∧ i < 315 ∨ 535 ≤ i ∧ i < 539 ∨ 759 ≤ i ∧ i < 1285 ∨ 1289 ≤ i :=
  (schedule i 19 (by decide)).trans (three_nineteen i)

theorem twenty_four (i : Nat) :
    Pass 24 (2855905+i) ↔
      1289 ≤ i ∧ i < 1957 ∨ 1961 ≤ i ∧ i < 2181 ∨ 2185 ≤ i ∧ i < 2405 ∨ 2409 ≤ i :=
  (schedule i 24 (by decide)).trans (three_twenty_four i)

/-- Each pair (multiplier, offset) marks the first failed start of a
temporary interruption. The initial wait does not count. -/
def Drop (m i : Nat) :=
  (m = 19 ∧ (i = 315 ∨ i = 539 ∨ i = 1285)) ∨
  (m = 20 ∧ i = 987) ∨ (m = 21 ∧ i = 763) ∨
  (m = 24 ∧ (i = 1957 ∨ i = 2181 ∨ i = 2405)) ∨
  (m = 25 ∧ i = 1733) ∨ (m = 26 ∧ i = 1509)

theorem loss (i m : Nat) (hm : 0 < m) :
    Pass m (2855905+i) ∧ ¬ Pass m (2855905+i+1) ↔ Drop m (i+1) := by
  rw [Nat.add_assoc,schedule _ _ hm,schedule _ _ hm,← cutoff _ _ hm,← cutoff _ _ hm]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and,Drop]
  grind only

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 2855905 S ↔ Drop m (S-2855905) := by
  constructor
  · rintro ⟨⟨n,rfl,before⟩,failed,_⟩
    rw [show 2855905+n+1-2855905=n+1 by omega]
    exact (loss n m hm).mp ⟨before,failed⟩
  · intro drop
    have b : 2855905 < S ∧ S < 2858314 := by unfold Drop at drop; omega
    let i := S-2855906
    have eq : S = 2855905+i+1 := by unfold i; omega
    rw [show S-2855905=i+1 by omega] at drop
    obtain ⟨before,no⟩ := (loss i m hm).mpr drop
    exact ⟨⟨i,eq,before⟩,by rwa [eq],2858314,b.2,(common _).mpr (by decide) m hm⟩

end AtlasFrontier.Short3000.LLRLRRLRLLLRR
