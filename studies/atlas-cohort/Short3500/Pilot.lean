import Short3500.Batch1
import Short3500.Batch2
import Short3500.Compare
import Short3500.RegionLLLRLLRLRRRLLL
import Short3500.RegionLLLLRRRRRLLLL
import Short3500.RegionLLRLLLRLRRRLRL
import Short3500.SitesLLLRLLRLRRRLLL
import Short3500.SitesLLLLRRRRRLLLL
import Short3500.SitesLLRLLLRLRRRLRL
import Short3500.SitesLLRLRRLLLRLRR
import Short16.Entry

/-! Four blank paths with observational onset plus one period
strictly above 3,000,000 and at most 3,250,000. -/
namespace AtlasFrontier.Short3500
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first4 := (block1 ++ block2).map liftRecord

theorem pilot : unique first4 ∧
    count first4 = ⟨4,12611482,2856,62,64,3,1,2,2,0⟩ ∧
    (first4.map fun r => r.c.delay).sum = 868 ∧
    (first4.all fun r => decide (3000000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 3250000)) = true :=
  by decide +kernel

end AtlasFrontier.Short3500
