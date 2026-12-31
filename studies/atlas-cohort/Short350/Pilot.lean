import Short350.Delay
import Short350.Batch1
import Short350.Batch2
import Short350.Batch3
import Short350.Batch4
import Short16.Entry

/-! First thirteen paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short350
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first13 := (block1 ++ block2 ++ block3 ++ block4).map liftRecord

theorem pilot : unique first13 ∧
    count first13 = ⟨13,3629404,8274,169,173,8,1,7,9,1⟩ ∧
    (first13.map fun r => r.c.delay).sum = 2900 ∧
    (first13.all fun r => decide (250000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 300000)) = true :=
  by decide +kernel

end AtlasFrontier.Short350
