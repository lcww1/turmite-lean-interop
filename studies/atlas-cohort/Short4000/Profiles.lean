import Short4000.Rows
import Short3000.Direction
import Short4000.SitesLRLLRLRLRLLLL
import Short4000.SitesLLRRRLRLRLLRLRLL
import Short4000.SitesLRRRRRLRRLLRLR
import Short4000.SitesLLRRLLRRRLRLL
import Short4000.SitesLLRLRLRRRLLRLR
import Short4000.SitesLLRLRLLLRRRLRLLL
import Short4000.SitesLLRLRLLLRLRLRRRR
import Short4000.SitesLRLRLRLRRLRLRRL

/-! Four exact spatial periods for each of the eight new blank walks. -/
namespace AtlasFrontier.Short4000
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
  ⟨liftRecord LRLLRLRLRLLLL.result,Sites.LRLLRLRLRLLLL.step,1,1,1,1,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LRLLRLRLRLLLL.stages⟩,
  ⟨liftRecord LLRRRLRLRLLRLRLL.result,Sites.LLRRRLRLRLLRLRLL.step,1,1,1,1,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRRRLRLRLLRLRLL.stages⟩,
  ⟨liftRecord LRRRRRLRRLLRLR.result,Sites.LRRRRRLRRLLRLR.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LRRRRRLRRLLRLR.stages⟩,
  ⟨liftRecord LLRRLLRRRLRLL.result,Sites.LLRRLLRRRLRLL.step,3,3,3,3,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRRLLRRRLRLL.stages⟩,
  ⟨liftRecord LLRLRLRRRLLRLR.result,Sites.LLRLRLRRRLLRLR.step,3,3,3,3,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRLRRRLLRLR.stages⟩,
  ⟨liftRecord LLRLRLLLRRRLRLLL.result,Sites.LLRLRLLLRRRLRLLL.step,6,6,6,3,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRLLLRRRLRLLL.stages⟩,
  ⟨liftRecord LLRLRLLLRLRLRRRR.result,Sites.LLRLRLLLRLRLRRRR.step,2,2,2,2,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LLRLRLLLRLRLRRRR.stages⟩,
  ⟨liftRecord LRLRLRLRRLRLRRL.result,Sites.LRLRLRLRRLRLRRL.step,1,1,1,1,
    by decide,rfl,Short3000.Direction.of_x (by decide) Sites.LRLRLRLRRLRLRRL.stages⟩]

theorem spatial_order : spatialRows.map SpatialRow.row = more := by rfl

theorem spatial_reductions :
    ((spatialRows.filter fun r => r.sites != r.ordered).map reductions) =
      [("LLRLRLLLRRRLRLLL",6,6,6,3)] :=
  by decide +kernel

theorem every_profile {r : Entry} (h : r ∈ more) :
    ∃ s ∈ spatialRows, s.row = r := by
  rw [← spatial_order] at h
  exact List.mem_map.mp h

end AtlasFrontier.Short4000
