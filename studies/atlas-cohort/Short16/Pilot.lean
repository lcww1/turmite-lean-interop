import Short16.Batch1
import Short16.Batch2
import Short16.Gap

namespace AtlasFrontier.Short16
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first7 := block1.map liftRecord ++ [LLRRRLRLRRLLLR.result] ++ block2.map liftRecord

theorem pilot : unique first7 ∧
    count first7 = ⟨7,720963,5646,110,115,6,0,6,3,0⟩ ∧
    (first7.map fun r => r.c.delay).sum = 1605 ∧
    (first7.all fun r => decide (100000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 105000)) = true :=
  by decide +kernel

end AtlasFrontier.Short16
