import ShortMillion.Batch1
import ShortMillion.Batch2
import ShortMillion.Batch3
import Short16.Entry

/-! First nine paths in the new replay range, in roster order. -/
namespace AtlasFrontier.ShortMillion
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first9 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first9 ∧
    count first9 = ⟨9,6884829,28830,330,333,3,3,2,6,1⟩ ∧
    (first9.map fun r => r.c.delay).sum = 5399 ∧
    (first9.all fun r => decide (700000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 800000)) = true :=
  by decide +kernel

end AtlasFrontier.ShortMillion
