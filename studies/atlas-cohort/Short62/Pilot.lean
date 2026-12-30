import Short62.Batch1
import Short62.Census

/-! The initial 13 spellings, with no dependence on the other 49. -/
namespace AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem pilot : uniqueWords block1 ∧
    count block1 = ⟨13,10003,3004,158,165,8,4,7,6,0⟩ ∧
    block1.all (fun r => r.c.obs + r.c.lag ≤ 1000) = true := by decide +kernel

end AtlasFrontier.Short62
