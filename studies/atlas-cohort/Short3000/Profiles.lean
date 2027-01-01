import Short3000.Rows
import Short3000.Direction
import Short3000.SitesLLRRRRLRLLLLR
import Short3000.SitesLLRLRLLRRLLLLRLL
import Short3000.SitesLRLRRLLLRLLLRRL
import Short3000.SitesLLRLLLLRLLRRRRRL
import Short3000.SitesLRRLRLLLRRRLLLRR
import Short3000.SitesLRLRRLRRRLRRL
import Short3000.SitesLLRRLRLLLLRR
import Short3000.SitesLLRRRLRLRRLLLLLR
import Short3000.SitesLRRLLRLRLLLLLLRL
import Short3000.SitesLLRLRRLRLLLRR
import Short3000.SitesLLRRLLRLLLRRRRRR
import Short3000.SitesLLRLRLLLLRLRRR
import Short3000.SitesLLRRRRLRLLLRRLRR

/-! Four exact spatial periods for each of the thirteen new blank walks. -/
namespace AtlasFrontier.Short3000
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
  exact_periods : Direction.Levels (ant row.c.band) step ordered counts phases sites

def reductions (r : SpatialRow) :=
  (r.row.c.spelling,r.ordered,r.counts,r.phases,r.sites)

def spatialRows : List SpatialRow := [
  ⟨liftRecord LLRRRRLRLLLLR.result,Sites.LLRRRRLRLLLLR.step,2,1,1,1,
    by decide,rfl,Sites.LLRRRRLRLLLLR.stages⟩,
  ⟨liftRecord LLRLRLLRRLLLLRLL.result,Sites.LLRLRLLRRLLLLRLL.step,2,2,2,2,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRLRLLRRLLLLRLL.stages⟩,
  ⟨liftRecord LRLRRLLLRLLLRRL.result,Sites.LRLRRLLLRLLLRRL.step,2,2,2,2,
    by decide,rfl,Direction.of_x (by decide) Sites.LRLRRLLLRLLLRRL.stages⟩,
  ⟨liftRecord LLRLLLLRLLRRRRRL.result,Sites.LLRLLLLRLLRRRRRL.step,2,2,2,2,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRLLLLRLLRRRRRL.stages⟩,
  ⟨liftRecord LRRLRLLLRRRLLLRR.result,Sites.LRRLRLLLRRRLLLRR.step,1,1,1,1,
    by decide,rfl,Direction.of_x (by decide) Sites.LRRLRLLLRRRLLLRR.stages⟩,
  ⟨liftRecord LRLRRLRRRLRRL.result,Sites.LRLRRLRRRLRRL.step,1,1,1,1,
    by decide,rfl,Direction.of_x (by decide) Sites.LRLRRLRRRLRRL.stages⟩,
  ⟨liftRecord LLRRLRLLLLRR.result,Sites.LLRRLRLLLLRR.step,2,2,2,2,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRRLRLLLLRR.stages⟩,
  ⟨liftRecord LLRRRLRLRRLLLLLR.result,Sites.LLRRRLRLRRLLLLLR.step,5,5,5,5,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRRRLRLRRLLLLLR.stages⟩,
  ⟨liftRecord LRRLLRLRLLLLLLRL.result,Sites.LRRLLRLRLLLLLLRL.step,2,2,2,1,
    by decide,rfl,Direction.of_x (by decide) Sites.LRRLLRLRLLLLLLRL.stages⟩,
  ⟨liftRecord LLRLRRLRLLLRR.result,Sites.LLRLRRLRLLLRR.step,2,2,2,2,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRLRRLRLLLRR.stages⟩,
  ⟨liftRecord LLRRLLRLLLRRRRRR.result,Sites.LLRRLLRLLLRRRRRR.step,4,4,4,4,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRRLLRLLLRRRRRR.stages⟩,
  ⟨liftRecord LLRLRLLLLRLRRR.result,Sites.LLRLRLLLLRLRRR.step,2,2,2,2,
    by decide,rfl,Direction.of_x (by decide) Sites.LLRLRLLLLRLRRR.stages⟩,
  ⟨liftRecord LLRRRRLRLLLRRLRR.result,Sites.LLRRRRLRLLLRRLRR.step,2,1,1,1,
    by decide,rfl,Sites.LLRRRRLRLLLRRLRR.stages⟩]

theorem spatial_order : spatialRows.map SpatialRow.row = more := by rfl

theorem spatial_reductions :
    ((spatialRows.filter fun r => r.sites != r.ordered).map reductions) =
      [("LLRRRRLRLLLLR",2,1,1,1),
       ("LRRLLRLRLLLLLLRL",2,2,2,1),
       ("LLRRRRLRLLLRRLRR",2,1,1,1)] :=
  by decide +kernel

theorem every_profile {r : Entry} (h : r ∈ more) :
    ∃ s ∈ spatialRows, s.row = r := by
  rw [← spatial_order] at h
  exact List.mem_map.mp h

end AtlasFrontier.Short3000
