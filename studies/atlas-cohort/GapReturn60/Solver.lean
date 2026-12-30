import GapBlank.Boundary
import GapReturn60.LLLLLLRRLRRR
import GapWalk.LLLLLLRRLRRR

/-! A second unseeded return. Use the transposed diagonal coordinates to
classify all period multiples, keeping the word and physical axes fixed. -/
namespace AtlasFrontier.GapReturn60.LLLLLLRRLRRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem blank_prefix : Prefix := GapWalk.LLLLLLRRLRRR.replay
theorem verified : Short62.Proved claim := proved blank_prefix

def axis : Diagonal := ⟨true,true,1,-44,58,-99,true,0,0⟩
def marks : List Cell := [
  (58,-15),(59,-12),(60,-11),(61,-10),(62,-9),(63,-8),(64,-1),(65,28),(66,29)]

theorem exterior : axis.Exterior band.word 560150 broad marks := by
  apply Diagonal.from_replay (P := ⟨58,-44,22,128⟩) (seg560150 blank_prefix) _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,ite_true,Frame.Inside,
    grid,GapWalk.LLLLLLRRLRRR.frame,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 560150 73 98 marks plan := by
  have walk : Path band.word 560150 98 path :=
    trace_sound (seg560150 blank_prefix) (by decide +kernel)
  have tail : axis.Tail band.word 560150 (560150+73) 98 := by
    apply Diagonal.certified (a:=axis) (wait:=73) (inventoryProof blank_prefix) walk verified.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      ite_true] at *
    omega
  have spec : Spectrum band.word 560150 98 axis.d :=
    ⟨verified.positive,verified.moves,(verified.boundary.onsets verified.events).2.2,
      fun hq e => verified.classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk _ (by decide +kernel)
  intro t h
  exact (verified.any_rectangle t).mp h

/-- Half-open intervals of failed offsets. Zero in the upper multiplier
field means the final band has no upper bound. -/
def bands : List Diagonal.Band := [
  ⟨1,23,[(0,73)]⟩,
  ⟨24,24,[(0,73),(129,171)]⟩,
  ⟨25,25,[(0,171)]⟩,
  ⟨26,26,[(0,171),(227,269),(325,367),(423,465),(521,563),(619,661)]⟩,
  ⟨27,31,[(0,661)]⟩,
  ⟨32,32,[(0,661),(717,759)]⟩,
  ⟨33,59,[(0,759)]⟩,
  ⟨60,60,[(0,759),(815,857),(913,955)]⟩,
  ⟨61,0,[(0,955)]⟩]

theorem multiples (i m : Nat) (hm : 0 < m) :
    Good band.word (560150+i) (98*m) (scale (1,1) m) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=10) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

end AtlasFrontier.GapReturn60.LLLLLLRRLRRR
