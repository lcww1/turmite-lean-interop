import GapBlank.Boundary
import Gap328.Classification

/-! The entire rectangle spectrum reduces to one marked cell. The
coordinates of all displacements and clock times remain physical. -/
namespace AtlasFrontier.Gap328
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- X = -y, Y = x. Both coordinates advance by two. -/
def axis : Diagonal := ⟨true,false,2,58,48,16,true,0,0⟩
def marks : List Cell := [(48,-66)]

theorem exterior : axis.Exterior band.word 508401 broad marks := by
  apply Diagonal.from_replay (P := ⟨48,-80,32,23⟩) seg508401 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
    Bool.false_eq_true,ite_false,ite_true,Frame.Inside,grid,Walk328.LLRRRLLLLRRLL.frame,
    Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 508401 322 328 marks plan := by
  have tail : axis.Tail band.word 508401 (508401+322) 328 := by
    apply Diagonal.certified (a:=axis) (wait:=322) conflicts walk observations
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
      Panel.Inside,Diagonal.d,broad,shift,Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 508401 328 axis.d :=
    ⟨positive,moves,(boundary.onsets observations).2.2,
      fun hq e => classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk _ (by decide +kernel)
  exact fun S h => ((passing S).mp h).1

def bands : List Diagonal.Band :=
  [⟨1,1,[(0,322),(372,644)]⟩,⟨2,0,[(0,644)]⟩]

def Pass (m S : Nat) := Good band.word S (328*m) (scale (2,-2) m)

theorem multiples (i m : Nat) (hm : 0 < m) :
    Pass m (508401+i) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=2) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (508401+i) ↔ (m = 1 ∧ 322 ≤ i ∧ i < 372) ∨ 644 ≤ i := by
  rw [multiples _ _ hm]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

/-- All long lags miss the initial fifty successes. The base lag alone
works there. From 509045 every positive multiple works. -/
theorem spectrum (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 0 < q ∧ 328 ∣ q ∧ v = scale (2,-2) (q/328) ∧
      ((q = 328 ∧ 508723 ≤ S ∧ S < 508773) ∨ 509045 ≤ S) := by
  rw [solver.all]
  change _ ∧ _ ∧ _ ∧ v = scale (2,-2) (q/328) ∧ _ ↔ _
  by_cases pos : 0 < q/328
  · rw [← solver.correct _ pos]
    change _ ∧ _ ∧ _ ∧ _ ∧ Pass (q/328) (508401+(S-508401)) ↔ _
    rw [schedule _ _ pos]
    constructor
    · rintro ⟨lo,hq,div,d,ok⟩
      have := Nat.mul_div_cancel' div
      refine ⟨hq,div,d,?_⟩
      omega
    · rintro ⟨hq,div,d,ok⟩
      have := Nat.mul_div_cancel' div
      refine ⟨by omega,hq,div,d,?_⟩
      omega
  have bad : ¬ (0 < q ∧ 328 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor
  · intro h; exact (bad ⟨h.2.1,h.2.2.1⟩).elim
  · intro h; exact (bad ⟨h.1,h.2.1⟩).elim

theorem exact_schedule (m S : Nat) (hm : 0 < m) :
    Pass m S ↔ (m = 1 ∧ 508723 ≤ S ∧ S < 508773) ∨ 509045 ≤ S := by
  by_cases lo : 508401 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ hm]
    omega
  constructor
  · intro yes; exact (lo ((solver.all _ _ _).mp yes).1).elim
  · omega

end AtlasFrontier.Gap328
