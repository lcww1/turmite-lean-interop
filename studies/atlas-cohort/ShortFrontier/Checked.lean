import ShortFrontier.Resume
import Segmented

/-! Single kernel replay target for the short frontier and both complete
blank-start examples. Clock totals describe separate executions. -/
namespace AtlasFrontier.Short
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem clocks :
    seeds.length = 126 ∧ seeds.length * 256 = 32256 ∧
    (rows.map Record.clock).sum = 195572938436 ∧
    (rows.map fun r => r.clock-256).sum = 195572906180 := by decide +kernel

end AtlasFrontier.Short
