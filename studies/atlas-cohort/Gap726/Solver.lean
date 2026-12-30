import GapBlank.Boundary
import Short62.Spectrum
import Short16.Classification
import LastFailure.Gaps

/-! The complete rectangle spectrum on a southwest diagonal highway.
The period, comparison board and finite path all come from Short16. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def axis : Diagonal := ⟨false,false,5,-3,36,-31,true,0,0⟩
def marks : List Cell := [(-36,-21),(-37,-26),(-38,-29),(-39,-30),(-40,-33),(-41,-34),(-43,-36),(-44,-39),(-45,-40),(-46,-43)]

theorem exterior : axis.Exterior band.word 101300 broad marks := by
  apply Diagonal.from_replay (P := ⟨-56,-48,21,52⟩) seg101300 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_false,ite_true,
    Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 101300 27 726 marks plan := by
  have tail : axis.Tail band.word 101300 (101300+27) 726 := by
    apply Diagonal.certified (a:=axis) (wait:=27) conflicts walk observations
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 101300 726 axis.d :=
    ⟨positive,moves,(boundary.onsets observations).2.2,
      fun hq e => classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk _ (by decide +kernel)
  intro t h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (lower t h)
  have tables := LastFailure.sound observations positive moves conflicts walk plan
    (by decide +kernel) (by decide +kernel)
  have no : ∀ n : Fin 27, LastFailure.accepts 726 (compile band.drift sites plan) n.val = false :=
    by decide +kernel
  have yes := (tables.query i).mp ((any_rectangle _).mp h)
  by_cases lt : i < 27
  · exact (Bool.false_ne_true ((no ⟨i,lt⟩).symm.trans yes)).elim
  omega

/-- Offsets of failed starts. The last multiplier bound is open-ended. -/
def bands : List Diagonal.Band := [
  ⟨1,1,[(0,27),(201,713)]⟩,
  ⟨2,2,[(0,751),(1045,1439)]⟩,
  ⟨3,3,[(0,1479),(1709,2165)]⟩,
  ⟨4,0,[(0,2165)]⟩]

def Pass (m S : Nat) := Good band.word S (726*m) (scale (-5,-5) m)

theorem multiples (i m : Nat) (hm : 0 < m) :
    Pass m (101300+i) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=3) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 101300 ≤ S ∧ 0 < q ∧ 726 ∣ q ∧ v = scale (-5,-5) (q/726) ∧
      Diagonal.accepts bands (q/726) (S-101300) := by
  rw [solver.all]
  by_cases pos : 0 < q/726
  · rw [← solver.correct _ pos]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => multiples _ _ pos
  have bad : ¬ (0 < q ∧ 726 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor <;> intro h <;> exact (bad ⟨h.2.1,h.2.2.1⟩).elim

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
