import Short4000.Witnesses
import Short4000.Batch1
import Short4000.Batch2
import Short4000.Batch3
import Short4000.RegionLRLLRLRLRLLLL
import Short4000.RegionLLRRRLRLRLLRLRLL
import Short4000.RegionLRRRRRLRRLLRLR
import Short4000.SitesLRLLRLRLRLLLL
import Short4000.SitesLLRRRLRLRLLRLRLL
import Short4000.SitesLRRRRRLRRLLRLR
import Short16.Entry

/-! Three blank paths with observational onset plus one period
strictly above 3,500,000 and at most 3,750,000. -/
namespace AtlasFrontier.Short4000
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first3 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first3 ∧
    count first3 = ⟨3,10755060,3180,66,67,2,0,2,2,0⟩ ∧
    (first3.map fun r => r.c.delay).sum = 223 ∧
    (first3.all fun r => decide (3500000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 3750000)) = true :=
  by decide +kernel

end AtlasFrontier.Short4000
