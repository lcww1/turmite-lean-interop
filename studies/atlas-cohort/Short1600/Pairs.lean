import Short1600.SitesLLRL
import Short1600.SitesLLRRRLLLRLLR
import Short1600.SitesLLLRLLLLRLLLLLRL
import Short1600.SitesLLLRLRRLLLLRRLRL
import Short1600.SitesLLLRLRRLRLRLLLLL
import Short1600.SitesLLRRRLLLRLRRRLLL
import Short1600.SitesLLRRRLLLRRLLLRLL
import Short1600.SitesLRLLRLLLLLLLLLRL

/-! Two strict reductions are possible together on a primitive rule.
Only LLRL in this file has its entrance proved here from blank. The other
seven imported profiles each display their additional hypothesis. -/
namespace AtlasFrontier.Short1600
open TurmiteInterop Short1300.Mask
set_option autoImplicit false

/-- The displacement (4,4) of LLRL is attached to its least temporal lag.
A shift by (2,2) preserves eventual visit counts and no smaller positive
diagonal shift does. Already (1,1) preserves the initial phase sets. -/
theorem double_reduction :
    AtlasCohort.primitive LastFailure.LLRL.band.word.turns = true ∧
    Spatial.Stages Spatial.LLRL.word (1,1) 4 2 1 1 :=
  ⟨LastFailure.LLRL.primitive, Spatial.LLRL.stages⟩

open Spatial.LLRL in
theorem distinguish :
    ¬ Spatial.Ordered word (1,1) 2 ∧ VisitPeriod word (1,1) 2 ∧
    ¬ VisitPeriod word (1,1) 1 ∧ PalettePeriod word (1,1) 1 ∧ Period word (1,1) 1 := by
  have h := double_reduction.2
  rw [h.ordered 2 (by decide),h.counts,h.counts,h.colours,h.sites]
  decide

end AtlasFrontier.Short1600
