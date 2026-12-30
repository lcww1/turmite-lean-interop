import GapBlank.Boundary
import Short62.Spectrum
import Short30.LLLLLRLLLRLRLLR
import LastFailure.Gaps

/-! The complete rectangle spectrum on a second type of gap return.
The period, comparison board and finite path all come from Short30. -/
namespace AtlasFrontier.Short30.LLLLLRLLLRLRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def axis : Diagonal := ⟨true,true,2,-24,28,-43,false,0,0⟩
def marks : List Cell := [(-8,29),(-7,30),(0,31)]

theorem exterior : axis.Exterior band.word 86451 broad marks := by
  apply Diagonal.from_replay (P := ⟨-24,28,48,5⟩) seg86451 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_false,ite_true,
    Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 86451 33 196 marks plan := by
  have walk : Path band.word 86451 196 path := trace_sound seg86451 (by decide +kernel)
  have tail : axis.Tail band.word 86451 (86451+33) 196 := by
    apply Diagonal.certified (a:=axis) (wait:=33) conflicts walk proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 86451 196 axis.d :=
    ⟨proved.positive,proved.moves,(proved.boundary.onsets proved.events).2.2,
      fun hq e => proved.classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk _ (by decide +kernel)
  intro t h
  exact (proved.any_rectangle t).mp h

/-- Offsets of failed starts. The last multiplier bound is open-ended. -/
def bands : List Diagonal.Band := [
  ⟨1,2,[(0,33)]⟩,
  ⟨3,3,[(0,33),(411,423)]⟩,
  ⟨4,4,[(0,33),(89,423)]⟩,
  ⟨5,6,[(0,423)]⟩,
  ⟨7,0,[(0,425)]⟩]

def Pass (m S : Nat) := Good band.word S (196*m) (scale (2,2) m)

theorem multiples (i m : Nat) (hm : 0 < m) :
    Pass m (86451+i) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=3) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 86451 ≤ S ∧ 0 < q ∧ 196 ∣ q ∧ v = scale (2,2) (q/196) ∧
      Diagonal.accepts bands (q/196) (S-86451) := by
  rw [solver.all]
  by_cases pos : 0 < q/196
  · rw [← solver.correct _ pos]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => multiples _ _ pos
  have bad : ¬ (0 < q ∧ 196 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor <;> intro h <;> exact (bad ⟨h.2.1,h.2.2.1⟩).elim

end AtlasFrontier.Short30.LLLLLRLLLRLRLLR
