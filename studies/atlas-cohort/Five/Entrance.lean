import ShortMillion.LRLRRLRRLRRLRLL
import Short62.Spectrum
import GapBlank.Boundary

/-! Reuse the exact blank state and the 610-step translation. In the
oriented coordinates X = -7y and Y = -5x both axes advance by 35. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Replay

def axis : Diagonal := ⟨false,false,1,-742,195,-873,true,6,4⟩

def marks : List Cell := [
  (-72,59),(-73,58),(-74,57),(-76,31),(-77,30),(-78,29),(-79,20),
  (-108,19),(-109,18),(-110,17),(-111,16),(-112,15),(-115,12),(-116,11),
  (-117,-50),(-120,-51),(-121,-52),(-122,-53)]

theorem exterior : axis.Exterior band.word 905365 broad marks := by
  apply Diagonal.from_replay (P := ⟨-122,-130,84,237⟩) seg905365 _ (by decide +kernel)
  intro z q h
  simp [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Frame.Inside,grid,Panel.Inside] at *
  omega

theorem walk : Path band.word 905365 610 path :=
  trace_sound seg905365 (by decide +kernel)

theorem solver : axis.Solver band.word 905365 100 610 marks plan := by
  have base : axis.Tail band.word 905365 (905365+100) 610 := by
    apply Diagonal.certified (a:=axis) (wait:=100) conflicts walk proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Panel.Inside,Diagonal.d,broad,shift] at *
    omega
  have spec : Spectrum band.word 905365 610 axis.d :=
    ⟨proved.positive,proved.moves,(boundary.onsets proved.events).2.2,
      fun hq tr => proved.classified.allowed hq tr⟩
  apply Diagonal.compile (B:=broad) spec base exterior.toBoundary walk _ (by decide +kernel)
  intro t h
  exact (proved.any_rectangle t).mp h

end AtlasFrontier.Five
