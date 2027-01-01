import Short2000.Rows
import Short2000.Triple
import Short2000.SitesLLLLRRRRLRLLRRLL
import Short2000.SitesLLRLLLLRLLRLLRR
import Short2000.SitesLRLRLRRRLLRLR
import Short2000.SitesLLRRLRLLLLLRLLR
import Short2000.SitesLRLLLRLRRLLLLRR
import Short2000.SitesLLRRRLLRLLRLRLLR
import Short2000.SitesLLRLLLRLLRLRR
import Short2000.SitesLLLLRLLLRLRLR
import Short2000.SitesLRRRLRLRLLLLRR
import Short2000.SitesLLRRLRLRLRLR
import Short2000.SitesLLLRLRRLRRLLRL
import Short2000.SitesLRLRRRLRRLRLRRR
import Short2000.SitesLLRLRRLRLLLRRLL
import Short2000.SitesLLLRLLLLRLLLRRRL
import Short2000.SitesLRLRRRRLRLLRRLR
import Short2000.SitesLLRLRRLRLLLLRLR
import Short2000.SitesLLLRLRRLLRRLRRL

/-! Spatial spectra for every newly checked blank walk, in export order. -/
namespace AtlasFrontier.Short2000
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
  primitive : Nat.gcd step.1.natAbs step.2.natAbs = 1
  displacement : scale step ordered = row.c.drift
  exact_periods : Short1600.Spatial.Stages (ant row.c.band) step ordered counts phases sites

def spatialRows : List SpatialRow := [
  ⟨liftRecord LLLLRRRRLRLLRRLL.result,Sites.LLLLRRRRLRLLRRLL.step,6,6,6,6,
    by decide,rfl,Sites.LLLLRRRRLRLLRRLL.stages⟩,
  ⟨liftRecord LLRLLLLRLLRLLRR.result,Sites.LLRLLLLRLLRLLRR.step,6,3,3,3,
    by decide,rfl,Sites.LLRLLLLRLLRLLRR.stages⟩,
  ⟨liftRecord LRLRLRRRLLRLR.result,Sites.LRLRLRRRLLRLR.step,1,1,1,1,
    by decide,rfl,Sites.LRLRLRRRLLRLR.stages⟩,
  ⟨liftRecord LLRRLRLLLLLRLLR.result,Sites.LLRRLRLLLLLRLLR.step,6,3,3,3,
    by decide,rfl,Sites.LLRRLRLLLLLRLLR.stages⟩,
  ⟨liftRecord LRLLLRLRRLLLLRR.result,Sites.LRLLLRLRRLLLLRR.step,6,6,6,6,
    by decide,rfl,Sites.LRLLLRLRRLLLLRR.stages⟩,
  ⟨liftRecord LLRRRLLRLLRLRLLR.result,Sites.LLRRRLLRLLRLRLLR.step,4,4,4,4,
    by decide,rfl,Sites.LLRRRLLRLLRLRLLR.stages⟩,
  ⟨liftRecord LLRLLLRLLRLRR.result,Sites.LLRLLLRLLRLRR.step,1,1,1,1,
    by decide,rfl,Sites.LLRLLLRLLRLRR.stages⟩,
  ⟨liftRecord LLLLRLLLRLRLR.result,Sites.LLLLRLLLRLRLR.step,2,2,2,2,
    by decide,rfl,Sites.LLLLRLLLRLRLR.stages⟩,
  ⟨liftRecord LRRRLRLRLLLLRR.result,Sites.LRRRLRLRLLLLRR.step,2,2,2,2,
    by decide,rfl,Sites.LRRRLRLRLLLLRR.stages⟩,
  ⟨liftRecord LLRRLRLRLRLR.result,Sites.LLRRLRLRLRLR.step,1,1,1,1,
    by decide,rfl,Sites.LLRRLRLRLRLR.stages⟩,
  ⟨liftRecord LLLRLRRLRRLLRL.result,Sites.LLLRLRRLRRLLRL.step,6,6,6,6,
    by decide,rfl,Sites.LLLRLRRLRRLLRL.stages⟩,
  ⟨liftRecord LRLRRRLRRLRLRRR.result,Sites.LRLRRRLRRLRLRRR.step,6,6,6,6,
    by decide,rfl,Sites.LRLRRRLRRLRLRRR.stages⟩,
  ⟨liftRecord LLRLRRLRLLLRRLL.result,Sites.LLRLRRLRLLLRRLL.step,6,6,2,2,
    by decide,rfl,Sites.LLRLRRLRLLLRRLL.stages⟩,
  ⟨liftRecord LLLRLLLLRLLLRRRL.result,Sites.LLLRLLLLRLLLRRRL.step,10,5,5,5,
    by decide,rfl,Sites.LLLRLLLLRLLLRRRL.stages⟩,
  ⟨liftRecord LRLRRRRLRLLRRLR.result,Sites.LRLRRRRLRLLRRLR.step,2,2,2,2,
    by decide,rfl,Sites.LRLRRRRLRLLRRLR.stages⟩,
  ⟨liftRecord LLRLRRLRLLLLRLR.result,Sites.LLRLRRLRLLLLRLR.step,2,2,2,2,
    by decide,rfl,Sites.LLRLRRLRLLLLRLR.stages⟩,
  ⟨liftRecord LLLRLRRLLRRLRRL.result,Sites.LLLRLRRLLRRLRRL.step,2,2,2,2,
    by decide,rfl,Sites.LLLRLRRLLRRLRRL.stages⟩]

theorem spatial_order : spatialRows.map SpatialRow.row = more := by rfl

def reductions (r : SpatialRow) :=
  (r.row.c.spelling,r.ordered,r.counts,r.phases,r.sites)

/-- The chain fields show that a reduction somewhere is equivalent to
a change between the two endpoints. -/
theorem spatial_reductions :
    ((spatialRows.filter fun r => r.sites != r.ordered).map reductions) =
      [("LLRLLLLRLLRLLRR",6,3,3,3), ("LLRRLRLLLLLRLLR",6,3,3,3),
       ("LLRLRRLRLLLRRLL",6,6,2,2), ("LLLRLLLLRLLLRRRL",10,5,5,5)] :=
  by decide +kernel

theorem every_profile {r : Entry} (h : r ∈ more) :
    ∃ s ∈ spatialRows, s.row = r := by
  rw [← spatial_order] at h
  exact List.mem_map.mp h

/-- Even without the measured spectra, every one of the new drifts is
too small in the divisibility order for three consecutive strict steps. -/
theorem no_triple (s : SpatialRow) (mem : s ∈ spatialRows) :
    Triple.Excluded (ant s.row.c.band) s.step s.ordered := by
  have test : (spatialRows.all fun r => Triple.small r.ordered) = true := by decide +kernel
  exact Triple.arithmetic (List.all_eq_true.mp test s mem)

end AtlasFrontier.Short2000
