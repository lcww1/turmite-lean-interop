import Short1600.Rows
import Short1600.SitesLLRLRLRRLLLRRL
import Short1600.SitesLLLLRLRRLLL
import Short1600.SitesLRRLRLLRRLRLR
import Short1600.SitesLLRRRLRRRLRLLL
import Short1600.SitesLLLRLLLLRRRLL
import Short1600.SitesLLLRRLRLLRRRL
import Short1600.SitesLLRLRLLRRLLLLR
import Short1600.SitesLLRLRRLRLLLRRL
import Short1600.SitesLLRLRRLLLLRLLR
import Short1600.SitesLLLLRLLRLLLRRLRL
import Short1600.SitesLLRLRLRRLLLLLRLL
import Short1600.SitesLRLRLRRLRRRRL
import Short1600.SitesLRRLLLRLLLRLLRL
import Short1600.SitesLLLRLLRRLRLLLLLL
import Short1600.SitesLLRRRLRRRRRLR
import Short1600.SitesLLRRRLLLRLLLLRR
import Short1600.SitesLLRLRLLLLRLRLRRL
import Short1600.SitesLLRRRLLL
import Short1600.SitesLLRRLRLRLLLRRL
import Short1600.SitesLRRLLLRLLLRLLRLL

/-! Spatial spectra for every newly checked blank walk, in export order. -/
namespace AtlasFrontier.Short1600
open TurmiteInterop TurmiteInterop.Itinerary Short16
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
  primitive : step.1 = 1 ∨ step.1 = -1
  displacement : scale step ordered = row.c.drift
  exact_periods : Spatial.Stages (ant row.c.band) step ordered counts phases sites

def spatialRows : List SpatialRow := [
  ⟨liftRecord LLRLRLRRLLLRRL.result,Spatial.LLRLRLRRLLLRRL.step,2,2,2,2,
    by decide,rfl,Spatial.LLRLRLRRLLLRRL.stages⟩,
  ⟨liftRecord LLLLRLRRLLL.result,Spatial.LLLLRLRRLLL.step,2,1,1,1,
    by decide,rfl,Spatial.LLLLRLRRLLL.stages⟩,
  ⟨liftRecord LRRLRLLRRLRLR.result,Spatial.LRRLRLLRRLRLR.step,2,2,2,2,
    by decide,rfl,Spatial.LRRLRLLRRLRLR.stages⟩,
  ⟨liftRecord LLRRRLRRRLRLLL.result,Spatial.LLRRRLRRRLRLLL.step,18,18,18,18,
    by decide,rfl,Spatial.LLRRRLRRRLRLLL.stages⟩,
  ⟨liftRecord LLLRLLLLRRRLL.result,Spatial.LLLRLLLLRRRLL.step,2,2,2,2,
    by decide,rfl,Spatial.LLLRLLLLRRRLL.stages⟩,
  ⟨liftRecord LLLRRLRLLRRRL.result,Spatial.LLLRRLRLLRRRL.step,11,11,11,11,
    by decide,rfl,Spatial.LLLRRLRLLRRRL.stages⟩,
  ⟨liftRecord LLRLRLLRRLLLLR.result,Spatial.LLRLRLLRRLLLLR.step,2,2,2,2,
    by decide,rfl,Spatial.LLRLRLLRRLLLLR.stages⟩,
  ⟨liftRecord LLRLRRLRLLLRRL.result,Spatial.LLRLRRLRLLLRRL.step,6,6,2,2,
    by decide,rfl,Spatial.LLRLRRLRLLLRRL.stages⟩,
  ⟨liftRecord LLRLRRLLLLRLLR.result,Spatial.LLRLRRLLLLRLLR.step,2,2,2,2,
    by decide,rfl,Spatial.LLRLRRLLLLRLLR.stages⟩,
  ⟨liftRecord LLLLRLLRLLLRRLRL.result,Spatial.LLLLRLLRLLLRRLRL.step,3,3,3,3,
    by decide,rfl,Spatial.LLLLRLLRLLLRRLRL.stages⟩,
  ⟨liftRecord LLRLRLRRLLLLLRLL.result,Spatial.LLRLRLRRLLLLLRLL.step,2,2,2,2,
    by decide,rfl,Spatial.LLRLRLRRLLLLLRLL.stages⟩,
  ⟨liftRecord LRLRLRRLRRRRL.result,Spatial.LRLRLRRLRRRRL.step,2,2,2,2,
    by decide,rfl,Spatial.LRLRLRRLRRRRL.stages⟩,
  ⟨liftRecord LRRLLLRLLLRLLRL.result,Spatial.LRRLLLRLLLRLLRL.step,6,6,6,6,
    by decide,rfl,Spatial.LRRLLLRLLLRLLRL.stages⟩,
  ⟨liftRecord LLLRLLRRLRLLLLLL.result,Spatial.LLLRLLRRLRLLLLLL.step,2,2,2,2,
    by decide,rfl,Spatial.LLLRLLRRLRLLLLLL.stages⟩,
  ⟨liftRecord LLRRRLRRRRRLR.result,Spatial.LLRRRLRRRRRLR.step,2,2,2,2,
    by decide,rfl,Spatial.LLRRRLRRRRRLR.stages⟩,
  ⟨liftRecord LLRRRLLLRLLLLRR.result,Spatial.LLRRRLLLRLLLLRR.step,2,1,1,1,
    by decide,rfl,Spatial.LLRRRLLLRLLLLRR.stages⟩,
  ⟨liftRecord LLRLRLLLLRLRLRRL.result,Spatial.LLRLRLLLLRLRLRRL.step,66,66,66,66,
    by decide,rfl,Spatial.LLRLRLLLLRLRLRRL.stages⟩,
  ⟨liftRecord LLRRRLLL.result,Spatial.LLRRRLLL.step,2,2,2,1,
    by decide,rfl,Spatial.LLRRRLLL.stages⟩,
  ⟨liftRecord LLRRLRLRLLLRRL.result,Spatial.LLRRLRLRLLLRRL.step,15,15,15,15,
    by decide,rfl,Spatial.LLRRLRLRLLLRRL.stages⟩,
  ⟨liftRecord LRRLLLRLLLRLLRLL.result,Spatial.LRRLLLRLLLRLLRLL.step,3,3,3,3,
    by decide,rfl,Spatial.LRRLLLRLLLRLLRLL.stages⟩]

theorem spatial_order : spatialRows.map SpatialRow.row = more := by rfl

def reductions (r : SpatialRow) :=
  (r.row.c.spelling,r.ordered,r.counts,r.phases,r.sites)

/-- The chain fields show that a reduction somewhere is equivalent to
a change between the two endpoints. -/
theorem spatial_reductions :
    ((spatialRows.filter fun r => r.sites != r.ordered).map reductions) =
      [("LLLLRLRRLLL",2,1,1,1), ("LLRLRRLRLLLRRL",6,6,2,2),
       ("LLRRRLLLRLLLLRR",2,1,1,1), ("LLRRRLLL",2,2,2,1)] :=
  by decide +kernel

theorem every_profile {r : Entry} (h : r ∈ more) :
    ∃ s ∈ spatialRows, s.row = r := by
  rw [← spatial_order] at h
  exact List.mem_map.mp h

end AtlasFrontier.Short1600
