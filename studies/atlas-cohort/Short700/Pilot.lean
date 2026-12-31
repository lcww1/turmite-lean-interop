import Short700.Batch1
import Short700.Batch2
import Short700.Batch3
import Short700.Batch4
import Short700.Batch5
import Short16.Entry

/-! First thirteen paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short700
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first13 := (block1 ++ block2 ++ block3 ++ block4 ++ block5).map liftRecord

theorem pilot : unique first13 ∧
    count first13 = ⟨13,7219561,23852,386,393,10,2,8,6,1⟩ ∧
    (first13.map fun r => r.c.delay).sum = 5818 ∧
    (first13.all fun r => decide (508349 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 600000)) = true :=
  by decide +kernel

end AtlasFrontier.Short700
