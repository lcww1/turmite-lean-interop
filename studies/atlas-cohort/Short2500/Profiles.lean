import Short2500.Rows
import Short2500.Trial
import Short2000.Profiles
import Short2500.SitesLRLRRLRLRLLLR
import Short2500.SitesLLLRLLRRLRLLLRRL
import Short2500.SitesLLRRLLRRLLRLLLL
import Short2500.SitesLRLRLRLRLLLRRRL
import Short2500.SitesLRLRRLRLRRLRLRL
import Short2500.SitesLLLRLLRLLRLLLLL
import Short2500.SitesLRLLRLRLLRRLLRLR
import Short2500.SitesLLLRLRRLRLRRLRRR
import Short2500.SitesLLRLRLLLLRLRLR
import Short2500.SitesLRRRRLRRRLLRR
import Short2500.SitesLLRLRLLRRLLLRRR
import Short2500.SitesLRLRLRRLLRLLRLLR
import Short2500.SitesLLLLLLLLLLLLRRLR
import Short2500.SitesLRRRLRRLLLRRRR
import Short2500.SitesLLRRRLRLRLLLLRLR

/-! Exact spatial profiles of all fifteen new walks, in roster order. -/
namespace AtlasFrontier.Short2500
open Short16
open Short2000 (SpatialRow reductions)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def spatialRows : List SpatialRow := [
  ⟨liftRecord LRLRRLRLRLLLR.result,Sites.LRLRRLRLRLLLR.step,10,10,10,10,
    by decide,rfl,Sites.LRLRRLRLRLLLR.stages⟩,
  ⟨liftRecord LLLRLLRRLRLLLRRL.result,Sites.LLLRLLRRLRLLLRRL.step,2,2,2,2,
    by decide,rfl,Sites.LLLRLLRRLRLLLRRL.stages⟩,
  ⟨liftRecord LLRRLLRRLLRLLLL.result,Sites.LLRRLLRRLLRLLLL.step,2,1,1,1,
    by decide,rfl,Sites.LLRRLLRRLLRLLLL.stages⟩,
  ⟨liftRecord LRLRLRLRLLLRRRL.result,Sites.LRLRLRLRLLLRRRL.step,1,1,1,1,
    by decide,rfl,Sites.LRLRLRLRLLLRRRL.stages⟩,
  ⟨liftRecord LRLRRLRLRRLRLRL.result,Sites.LRLRRLRLRRLRLRL.step,1,1,1,1,
    by decide,rfl,Sites.LRLRRLRLRRLRLRL.stages⟩,
  ⟨liftRecord LLLRLLRLLRLLLLL.result,Sites.LLLRLLRLLRLLLLL.step,2,2,2,2,
    by decide,rfl,Sites.LLLRLLRLLRLLLLL.stages⟩,
  ⟨liftRecord LRLLRLRLLRRLLRLR.result,Sites.LRLLRLRLLRRLLRLR.step,8,8,8,8,
    by decide,rfl,Sites.LRLLRLRLLRRLLRLR.stages⟩,
  ⟨liftRecord LLLRLRRLRLRRLRRR.result,Sites.LLLRLRRLRLRRLRRR.step,2,2,2,2,
    by decide,rfl,Sites.LLLRLRRLRLRRLRRR.stages⟩,
  ⟨LLRLRLLLLRLRLR.result,Sites.LLRLRLLLLRLRLR.step,2,2,2,2,
    by decide,rfl,Sites.LLRLRLLLLRLRLR.stages⟩,
  ⟨liftRecord LRRRRLRRRLLRR.result,Sites.LRRRRLRRRLLRR.step,2,2,2,2,
    by decide,rfl,Sites.LRRRRLRRRLLRR.stages⟩,
  ⟨liftRecord LLRLRLLRRLLLRRR.result,Sites.LLRLRLLRRLLLRRR.step,2,2,2,2,
    by decide,rfl,Sites.LLRLRLLRRLLLRRR.stages⟩,
  ⟨liftRecord LRLRLRRLLRLLRLLR.result,Sites.LRLRLRRLLRLLRLLR.step,1,1,1,1,
    by decide,rfl,Sites.LRLRLRRLLRLLRLLR.stages⟩,
  ⟨liftRecord LLLLLLLLLLLLRRLR.result,Sites.LLLLLLLLLLLLRRLR.step,6,6,6,6,
    by decide,rfl,Sites.LLLLLLLLLLLLRRLR.stages⟩,
  ⟨liftRecord LRRRLRRLLLRRRR.result,Sites.LRRRLRRLLLRRRR.step,3,3,3,3,
    by decide,rfl,Sites.LRRRLRRLLLRRRR.stages⟩,
  ⟨liftRecord LLRRRLRLRLLLLRLR.result,Sites.LLRRRLRLRLLLLRLR.step,14,14,14,14,
    by decide,rfl,Sites.LLRRRLRLRLLLLRLR.stages⟩]

theorem spatial_order : spatialRows.map SpatialRow.row = more := by rfl

theorem spatial_reductions :
    ((spatialRows.filter fun r => r.sites != r.ordered).map reductions) =
      [("LLRRLLRRLLRLLLL",2,1,1,1)] :=
  by decide +kernel

theorem every_profile {r : Entry} (h : r ∈ more) :
    ∃ s ∈ spatialRows, s.row = r := by
  rw [← spatial_order] at h
  exact List.mem_map.mp h

end AtlasFrontier.Short2500
