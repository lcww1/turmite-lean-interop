import Ten.LLRRRLLRLRLLLRR
import Short62.Spectrum
import GapBlank.Boundary

import Ten.Geometry

/-! Connect the complete blank replay to a solver for every lag. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Replay

theorem exterior : axis.Exterior band.word 9620165 broad marks := by
  apply Diagonal.from_replay (P := quadrant) seg9620165 _ checked
  intro z q h
  simp [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Frame.Inside,grid,quadrant,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 9620165 0 172 marks plan := by
  have base : axis.Tail band.word 9620165 (9620165+0) 172 := by
    apply Diagonal.certified (a:=axis) (wait:=0) conflicts traced proved.events
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Panel.Inside,Diagonal.d,broad,shift] at *
    omega
  have spec : Spectrum band.word 9620165 172 axis.d :=
    ⟨proved.positive,proved.moves,(boundary.onsets proved.events).2.2,
      fun hq tr => proved.classified.allowed hq tr⟩
  apply Diagonal.compile (B:=broad) spec base exterior.toBoundary traced _ (by decide +kernel)
  intro t h
  exact (proved.any_rectangle t).mp h

end AtlasFrontier.Ten
