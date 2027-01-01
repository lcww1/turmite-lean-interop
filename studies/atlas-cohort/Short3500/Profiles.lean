import Short3500.Rows
import Short3000.Direction
import Short3500.SitesLLLRLLRLRRRLLL
import Short3500.SitesLLLLRRRRRLLLL
import Short3500.SitesLLRLLLRLRRRLRL
import Short3500.SitesLLRLRRLLLRLRR
import Short3500.SitesLLRLRLLRRLLLRRRR
import Short3500.SitesLLRLRRLRLLRRLRLL
import Short3500.SitesLLRLRLRRLLLRR

/-! Four exact spatial periods for each of the seven new blank walks. -/
namespace AtlasFrontier.Short3500
open Short16
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure SpatialRow where
  row : Entry
  step : Cell
  ordered : Nat
  counts : Nat
  phases : Nat
  sites : Nat
  primitive : Nat.gcd step.1.natAbs step.2.natAbs = 1
  displacement : scale step ordered = row.c.drift
  exact_periods : Short3000.Direction.Levels (ant row.c.band) step ordered counts phases sites

def reductions (r : SpatialRow) :=
  (r.row.c.spelling,r.ordered,r.counts,r.phases,r.sites)

def spatialRows : List SpatialRow := [
  ⟨liftRecord LLLRLLRLRRRLLL.result,Sites.LLLRLLRLRRRLLL.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLLRLLRLRRRLLL.stages⟩,
  ⟨liftRecord LLLLRRRRRLLLL.result,Sites.LLLLRRRRRLLLL.step,6,3,3,3,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLLLRRRRRLLLL.stages⟩,
  ⟨liftRecord LLRLLLRLRRRLRL.result,Sites.LLRLLLRLRRRLRL.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLLLRLRRRLRL.stages⟩,
  ⟨liftRecord LLRLRRLLLRLRR.result,Sites.LLRLRRLLLRLRR.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRRLLLRLRR.stages⟩,
  ⟨liftRecord LLRLRLLRRLLLRRRR.result,Sites.LLRLRLLRRLLLRRRR.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRLLRRLLLRRRR.stages⟩,
  ⟨liftRecord LLRLRRLRLLRRLRLL.result,Sites.LLRLRRLRLLRRLRLL.step,6,6,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRRLRLLRRLRLL.stages⟩,
  ⟨liftRecord LLRLRLRRLLLRR.result,Sites.LLRLRLRRLLLRR.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRLRRLLLRR.stages⟩]

theorem spatial_order : spatialRows.map SpatialRow.row = more := by rfl

theorem spatial_reductions :
    ((spatialRows.filter fun r => r.sites != r.ordered).map reductions) =
      [("LLLLRRRRRLLLL",6,3,3,3),
       ("LLRLRRLRLLRRLRLL",6,6,2,2)] :=
  by decide +kernel

theorem every_profile {r : Entry} (h : r ∈ more) :
    ∃ s ∈ spatialRows, s.row = r := by
  rw [← spatial_order] at h
  exact List.mem_map.mp h

end AtlasFrontier.Short3500
