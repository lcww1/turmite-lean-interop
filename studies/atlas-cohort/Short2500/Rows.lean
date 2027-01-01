import Short2500.Pilot
import Short2500.Batch4
import Short2500.Batch5
import Short2500.Batch6
import Short2500.Gap

namespace AtlasFrontier.Short2500
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later : List Entry :=
  [liftRecord LLLRLRRLRLRRLRRR.result,LLRLRLLLLRLRLR.result,liftRecord LRRRRLRRRLLRR.result] ++
    (block5 ++ block6).map liftRecord
def more := first7 ++ later

theorem roster : unique more ∧ more.length = 15 ∧
    count later = ⟨8,18906934,8764,159,164,7,2,6,3,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 4077 ∧
    (later.all fun r => decide (2200000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2500000)) = true :=
  by decide +kernel

end AtlasFrontier.Short2500
