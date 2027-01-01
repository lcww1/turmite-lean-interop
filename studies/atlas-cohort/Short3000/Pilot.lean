import Short3000.Batch1
import Short3000.Batch2
import Short3000.Batch3
import Short16.Entry

/-! Seven blank paths with observational onset plus one period
strictly above 2,500,000 and at most 2,750,000. -/
namespace AtlasFrontier.Short3000
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first7 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first7 ∧
    count first7 = ⟨7,18553049,2408,62,67,5,4,1,2,0⟩ ∧
    (first7.map fun r => r.c.delay).sum = 391 ∧
    (first7.all fun r => decide (2500000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2750000)) = true :=
  by decide +kernel

end AtlasFrontier.Short3000
