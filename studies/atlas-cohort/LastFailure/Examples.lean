import LastFailure.Data
import FinalR

/-! Recover both LLR lags and both final-R cases by the same finite method. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace Single
open FinalR.LLR

def search : Panel := ⟨-2,-4,6,6⟩
theorem conflicts : Inventory band.word 39 18 (-1, -1) broad sites := by
  have same : inventory grid at39 at57 broad search (-1, -1) = sites := by decide +kernel
  rw [← same]
  apply inventory_sound seg39 seg57 (by decide)
  rintro z ⟨x,k,h,rfl⟩ inside
  simp only [Panel.Inside,Frame.Inside,search,broad,grid,window,Window.frame,shift] at *
  omega

def path := (trace band grid 18 at39).getD []

theorem walk : Path band.word 39 18 path :=
  trace_sound seg39 (by decide +kernel)

theorem schedule : Correct band.word 39 18 (-1, -1) rows := by
  apply Correct.regroup (before := compile (-1, -1) sites plan)
  · exact sound clock.events (by decide) (by decide) conflicts walk plan
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem exact_last : lastFailed 39 18 rows = some 55 := by decide +kernel

end Single

namespace Double
open FinalR.LLR

def at75 : Snapshot := ⟨(0,-3),.west,0x2200020020200120200010020110002200⟩
theorem seg75 : grid.Segment (ant band) initial at75 75 :=
  seg74.append (Frame.certify (n := 1) (by decide +kernel))

theorem twice : Translation.Events band.word (-2,-2) 36 39 := by
  intro i hi
  exact (repeat_observe clock.events i hi 2).trans (by simp [translate,shift])

def search : Panel := ⟨-2,-4,6,6⟩
theorem conflicts : Inventory band.word 39 36 (-2, -2) broad sites := by
  have same : inventory grid at39 at75 broad search (-2, -2) = sites := by decide +kernel
  rw [← same]
  apply inventory_sound seg39 seg75 (by decide)
  rintro z ⟨x,k,h,rfl⟩ inside
  simp only [Panel.Inside,Frame.Inside,search,broad,grid,window,Window.frame,shift] at *
  omega

def path := (trace band grid 36 at39).getD []

theorem walk : Path band.word 39 36 path :=
  trace_sound seg39 (by decide +kernel)

theorem schedule : Correct band.word 39 36 (-2, -2) rows := by
  apply Correct.regroup (before := compile (-2, -2) sites plan)
  · exact sound twice (by decide) (by decide) conflicts walk plan
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem exact_last : lastFailed 39 36 rows = some 55 := by decide +kernel

end Double

namespace Short
open FinalR.Short

def search : Panel := ⟨1,-12,13,12⟩
theorem conflicts : Inventory band.word 334 326 (7, -7) broad sites := by
  have same : inventory grid at334 at660 broad search (7, -7) = sites := by decide +kernel
  rw [← same]
  apply inventory_sound seg334 seg660 (by decide)
  rintro z ⟨x,k,h,rfl⟩ inside
  simp only [Panel.Inside,Frame.Inside,search,broad,grid,window,Window.frame,shift] at *
  omega

def path := (trace band grid 326 at334).getD []

theorem walk : Path band.word 334 326 path :=
  trace_sound seg334 (by decide +kernel)

theorem schedule : Correct band.word 334 326 (7, -7) rows := by
  apply Correct.regroup (before := compile (7, -7) sites plan)
  · exact sound clock.events (by decide) (by decide) conflicts walk plan
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem exact_last : lastFailed 334 326 rows = some 354 := by decide +kernel

end Short

namespace Long
open FinalR.Long

def search : Panel := ⟨-11,-11,10,11⟩
theorem conflicts : Inventory band.word 275 386 (-7, -7) broad sites := by
  have same : inventory grid at275 at661 broad search (-7, -7) = sites := by decide +kernel
  rw [← same]
  apply inventory_sound seg275 seg661 (by decide)
  rintro z ⟨x,k,h,rfl⟩ inside
  simp only [Panel.Inside,Frame.Inside,search,broad,grid,window,Window.frame,shift] at *
  omega

def path := (trace band grid 386 at275).getD []

theorem walk : Path band.word 275 386 path :=
  trace_sound seg275 (by decide +kernel)

theorem schedule : Correct band.word 275 386 (-7, -7) rows := by
  apply Correct.regroup (before := compile (-7, -7) sites plan)
  · exact sound clock.events (by decide) (by decide) conflicts walk plan
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem exact_last : lastFailed 275 386 rows = none := by decide +kernel

end Long

end AtlasFrontier.LastFailure
