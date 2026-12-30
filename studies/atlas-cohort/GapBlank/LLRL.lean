import GapBlank.Boundary
import LastFailure.Classification

/-! An interruption returns at multiplier eight on an unseeded primitive
trajectory. Reuse the original blank replay, including its entire board. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def axis : Diagonal := ⟨true,true,4,-48,50,-91,false,0,0⟩
def marks : List Cell := [
  (-34,51),(-33,54),(-30,55),(-26,59),(-25,60),(6,63),(7,66),(8,67),(17,68),(18,69)]

theorem exterior : axis.Exterior band.word 256241 broad marks := by
  apply Diagonal.from_replay (P := ⟨-48,50,112,22⟩) seg256241 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_false,ite_true,Frame.Inside,
    grid,window,Window.frame,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 256241 43 384 marks plan := by
  have tail : axis.Tail band.word 256241 (256241+43) 384 := by
    apply Diagonal.certified (a:=axis) (wait:=43) conflicts walk translation
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 256241 384 axis.d :=
    ⟨clock.positive,clock.moves,clock.events_iff,fun hq e => clock.only hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary walk _ (by decide +kernel)
  intro t h
  rw [any_lag] at h
  omega

/-- Failed intervals of offsets, with right endpoints excluded. An upper
multiplier bound of zero denotes the infinite tail. -/
def bands : List Diagonal.Band := [
  ⟨1,1,[(0,43),(77,229),(461,613)]⟩,
  ⟨2,2,[(0,647),(799,1161)]⟩,
  ⟨3,7,[(0,1161)]⟩,
  ⟨8,8,[(0,1161),(1613,1765),(1787,1799)]⟩,
  ⟨9,9,[(0,1161),(1183,1799)]⟩,
  ⟨10,10,[(0,1799),(1833,1929),(1951,1963)]⟩,
  ⟨11,0,[(0,1963)]⟩]

theorem multiples (i m : Nat) (hm : 0 < m) :
    Good band.word (256241+i) (384*m) (scale (4,4) m) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=6) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

end AtlasFrontier.LastFailure.LLRL
