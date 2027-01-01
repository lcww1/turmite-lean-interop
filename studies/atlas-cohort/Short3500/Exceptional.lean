import Short3500.Marks
import Short3500.LLRLRRLLLRLRR

/-! Lag 232 is permanently available after the first success.
Longer lags can still have two separate interruptions. -/
namespace AtlasFrontier.Short3500.LLRLRRLLLRLRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay Short62
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 256000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem exterior : axis.Exterior band.word 3242097 broad marks := by
  apply Diagonal.from_replay (P := ⟨-122,-108,10,182⟩) seg3242097 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
    Bool.false_eq_true,ite_false,ite_true,Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 3242097 0 232 marks plan := by
  have tail : axis.Tail band.word 3242097 (3242097+0) 232 := by
    apply Diagonal.certified (a:=axis) (wait:=0) conflicts traced proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
      Panel.Inside,Diagonal.d,broad,shift,Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 3242097 232 axis.d :=
    ⟨proved.positive,proved.moves,(boundary.onsets proved.events).2.2,
      fun hq e => proved.classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary traced _ (by decide +kernel)
  exact fun S h => (proved.any_rectangle S).mp h

def Pass (m S : Nat) := Good band.word S (232*m) (scale (-2,-2) m)

/-- Offsets are measured from the observational onset. -/
theorem schedule (i m : Nat) (hm : 0 < m) :
    Pass m (3242097+i) ↔ 1030 ≤ i ∨ m ≤ ceiling i := by
  rw [← cutoff _ _ hm]
  exact solver.table (K:=5) hm (covered hm) (by decide +kernel) i

/-- Complete test, including the physical displacement and lags
which are not multiples of the least period. -/
theorem spectrum (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 3242097 ≤ S ∧ 0 < q ∧ 232 ∣ q ∧ v = scale (-2,-2) (q/232) ∧
      (3243127 ≤ S ∨ q/232 ≤ ceiling (S-3242097)) := by
  constructor
  · intro yes
    have lo : 3242097 ≤ S := (proved.any_rectangle S).mp ⟨q,v,yes⟩
    have spec := (solver.all S q v).mp yes
    have eq := Nat.mul_div_cancel' spec.2.2.1
    have hm : 0 < q/232 := by omega
    refine ⟨lo,spec.2.1,spec.2.2.1,spec.2.2.2.1,?_⟩
    have ok : Pass (q/232) (3242097+(S-3242097)) := by
      change Good band.word _ _ (scale axis.d _)
      rwa [Nat.add_sub_of_le spec.1,eq,← spec.2.2.2.1]
    have := (schedule _ _ hm).mp ok
    omega
  rintro ⟨lo,hq,div,rfl,bound⟩
  have eq := Nat.mul_div_cancel' div
  have ok := (schedule (S-3242097) (q/232) (by omega)).mpr (by omega)
  unfold Pass at ok
  rwa [eq,Nat.add_sub_of_le (show 3242097 ≤ S by omega)] at ok

/-- Downward closure for this walk holds even without divisibility. -/
theorem downward {m n S : Nat} (hn : 0 < n) (le : n ≤ m) (yes : Pass m S) : Pass n S := by
  have lo : 3242097 ≤ S := (proved.any_rectangle S).mp ⟨_,_,yes⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3242097 ≤ S by omega)
  exact (schedule _ _ hn).mpr (((schedule i m (by omega)).mp yes).imp_right
    (fun h => Nat.le_trans le h))

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 3243127 ≤ S := by
  constructor
  · intro good
    have lo : 3242097 ≤ S := (proved.any_rectangle S).mp ⟨_,_,good 27 (by decide)⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3242097 ≤ S by omega)
    have := (schedule i 27 (by decide)).mp (good _ (by decide))
    have := bounded i
    omega
  · intro lo m hm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3242097 ≤ S by omega)
    exact (schedule i m hm).mpr (Or.inl (by omega))

/-- Multiplier 24 loses access twice, each time for 42 starts. -/
theorem twenty_four (i : Nat) :
    Pass 24 (3242097+i) ↔ i < 524 ∨ 566 ≤ i ∧ i < 756 ∨ 798 ≤ i := by
  rw [schedule _ _ (by decide),← cutoff _ _ (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

theorem twenty_five (i : Nat) :
    Pass 25 (3242097+i) ↔ i < 60 ∨ 102 ≤ i ∧ i < 292 ∨ 798 ≤ i := by
  rw [schedule _ _ (by decide),← cutoff _ _ (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

theorem twenty_six (i : Nat) :
    Pass 26 (3242097+i) ↔ 798 ≤ i ∧ i < 862 ∨ 928 ≤ i ∧ i < 988 ∨ 1030 ≤ i := by
  rw [schedule _ _ (by decide),← cutoff _ _ (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

/-- Every start where success is temporarily lost. -/
def Drop (m i : Nat) :=
  (m = 24 ∧ (i = 524 ∨ i = 756)) ∨ (m = 25 ∧ (i = 60 ∨ i = 292)) ∨
  (m = 26 ∧ (i = 862 ∨ i = 988))

theorem loss (i m : Nat) (hm : 0 < m) :
    Pass m (3242097+i) ∧ ¬ Pass m (3242097+i+1) ↔ Drop m (i+1) := by
  rw [Nat.add_assoc,schedule _ _ hm,schedule _ _ hm,← cutoff _ _ hm,← cutoff _ _ hm]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and,Drop]
  grind only

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 3242097 S ↔ Drop m (S-3242097) := by
  constructor
  · rintro ⟨⟨n,rfl,before⟩,failed,_⟩
    rw [show 3242097+n+1-3242097=n+1 by omega]
    exact (loss n m hm).mp ⟨before,failed⟩
  · intro drop
    have b : 3242097 < S ∧ S < 3243127 := by unfold Drop at drop; omega
    let i := S-3242098
    have eq : S = 3242097+i+1 := by unfold i; omega
    rw [show S-3242097=i+1 by omega] at drop
    obtain ⟨before,no⟩ := (loss i m hm).mpr drop
    exact ⟨⟨i,eq,before⟩,by rwa [eq],3243127,b.2,(common _).mpr (by decide) m hm⟩

end AtlasFrontier.Short3500.LLRLRRLLLRLRR
