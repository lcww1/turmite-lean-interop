import Short508.Delay
import Short508.East
import Short508.Choices
import Short508.Batch1
import Short508.Batch2
import Short508.Batch3
import Short508.Batch4
import Short508.Batch5
import Short16.Entry

/-! First fifteen paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short508
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first15 := (block1 ++ block2 ++ block3 ++ block4 ++ block5).map liftRecord

theorem pilot : unique first15 ∧
    count first15 = ⟨15,5879377,13116,211,219,9,3,7,8,0⟩ ∧
    (first15.map fun r => r.c.delay).sum = 1189 ∧
    (first15.all fun r => decide (350000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 450000)) = true :=
  by decide +kernel

end AtlasFrontier.Short508
