import GapBlank.Boundary
import Short62.Spectrum
import Short18.LLRLRRLLLLLLRL
import LastFailure.Gaps

/-! The complete rectangle spectrum on a northwest diagonal highway.
The period, comparison board and finite path all come from Short18. -/
namespace AtlasFrontier.Short18.LLRLRRLLLLLLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def axis : Diagonal := ⟨false,true,2,0,65,-56,false,0,0⟩
def marks : List Cell := [(-42, 66), (-45, 67)]

theorem walk : Path band.word 165334 260 path :=
  trace_sound seg165334 (by decide +kernel)

theorem exterior : axis.Exterior band.word 165334 broad marks := by
  apply Diagonal.from_replay (P := ⟨-67,65,68,13⟩) seg165334 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_false,ite_true,
    Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 165334 256 260 marks plan := by
  have tail : axis.Tail band.word 165334 (165334+256) 260 := by
    apply Diagonal.certified (a:=axis) (wait:=256) conflicts walk proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 165334 260 axis.d :=
    ⟨proved.positive,proved.moves,(boundary.onsets proved.events).2.2,
      fun hq e => proved.classified.allowed hq e⟩
  exact Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk
    (fun t => (proved.any_rectangle t).mp) (by decide +kernel)

/-- Offsets of failed starts. The last multiplier bound is open-ended. -/
def bands : List Diagonal.Band := [
  ⟨1,14,[(0,256)]⟩,
  ⟨15,15,[(0,256),(470,516)]⟩,
  ⟨16,16,[(0,516)]⟩,
  ⟨17,0,[(0,518)]⟩]

def Pass (m S : Nat) := Good band.word S (260*m) (scale (-2,2) m)

theorem multiples (i m : Nat) (hm : 0 < m) :
    Pass m (165334+i) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=2) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 165334 ≤ S ∧ 0 < q ∧ 260 ∣ q ∧ v = scale (-2,2) (q/260) ∧
      Diagonal.accepts bands (q/260) (S-165334) := by
  rw [solver.all]
  by_cases pos : 0 < q/260
  · rw [← solver.correct _ pos]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => multiples _ _ pos
  have bad : ¬ (0 < q ∧ 260 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor <;> intro h <;> exact (bad ⟨h.2.1,h.2.2.1⟩).elim

end AtlasFrontier.Short18.LLRLRRLLLLLLRL
