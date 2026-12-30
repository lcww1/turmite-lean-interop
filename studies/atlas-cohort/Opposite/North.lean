import GapBlank.Boundary
import Short62.Spectrum
import Short18.LLLLLRRRLLL
import LastFailure.Gaps

/-! The complete rectangle spectrum on a northwest diagonal highway.
The period, comparison board and finite path all come from Short18. -/
namespace AtlasFrontier.Short18.LLLLLRRRLLL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def axis : Diagonal := ⟨false,true,2,2,29,-24,true,0,0⟩
def marks : List Cell := [(-29, 13), (-30, 14), (-31, 17), (-32, 18)]

theorem walk : Path band.word 143356 136 path :=
  trace_sound seg143356 (by decide +kernel)

theorem exterior : axis.Exterior band.word 143356 broad marks := by
  apply Diagonal.from_replay (P := ⟨-34,2,6,36⟩) seg143356 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_false,ite_true,
    Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 143356 49 136 marks plan := by
  have tail : axis.Tail band.word 143356 (143356+49) 136 := by
    apply Diagonal.certified (a:=axis) (wait:=49) conflicts walk proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 143356 136 axis.d :=
    ⟨proved.positive,proved.moves,(boundary.onsets proved.events).2.2,
      fun hq e => proved.classified.allowed hq e⟩
  exact Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk
    (fun t => (proved.any_rectangle t).mp) (by decide +kernel)

/-- Offsets of failed starts. The last multiplier bound is open-ended. -/
def bands : List Diagonal.Band := [
  ⟨1,2,[(0,49)]⟩,
  ⟨3,3,[(0,49),(161,185)]⟩,
  ⟨4,4,[(0,185),(297,321)]⟩,
  ⟨5,0,[(0,321)]⟩]

def Pass (m S : Nat) := Good band.word S (136*m) (scale (-2,2) m)

theorem multiples (i m : Nat) (hm : 0 < m) :
    Pass m (143356+i) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=3) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 143356 ≤ S ∧ 0 < q ∧ 136 ∣ q ∧ v = scale (-2,2) (q/136) ∧
      Diagonal.accepts bands (q/136) (S-143356) := by
  rw [solver.all]
  by_cases pos : 0 < q/136
  · rw [← solver.correct _ pos]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => multiples _ _ pos
  have bad : ¬ (0 < q ∧ 136 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor <;> intro h <;> exact (bad ⟨h.2.1,h.2.2.1⟩).elim

end AtlasFrontier.Short18.LLLLLRRRLLL
