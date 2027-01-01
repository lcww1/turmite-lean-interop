import Short2000.Batch1
import Short2000.Batch2
import Short2000.Batch3
import Short16.Entry

/-! First seven paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short2000
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first7 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first7 ∧
    count first7 = ⟨7,11759167,4660,144,147,6,1,5,4,0⟩ ∧
    (first7.map fun r => r.c.delay).sum = 1734 ∧
    (first7.all fun r => decide (1600000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 1800000)) = true :=
  by decide +kernel

end AtlasFrontier.Short2000
