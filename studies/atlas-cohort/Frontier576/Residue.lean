import Frontier576.Comparisons
import Frontier576

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 77 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 50 ∧
    comparisons.countP (fun c => !c.accepts) = 12 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem both_checks (c : Comparison) :
    checkMinimum ((departures c.row.band c.row.period c.row.start).reverse.map
      (driftKey c.row.band.drift)) c.row.minimum = true ∧
    checkMinimum (lineBlock c.row) c.minimum = true :=
  ⟨c.row.proof.count,c.check⟩

namespace Horizontal
open TurmiteLean.Highways.Frontier.LLLLRLRRLLLLRLLL

abbrev sample := lineLLLLRLRRLLLLRLLL

theorem counterexample :
    band.drift = (-4,0) ∧ period = 512 ∧ sample.row.minimum = 2 ∧ sample.minimum = 10 ∧
    rotationTest (ant band) 2 = true ∧ rotationTest (ant band) 10 = false :=
  by decide +kernel

theorem actual :
    Classified band (PowerTransfer.state (band.expand a0)) 0 512 2 true ∧
    (sample.row.Hit → Classified band blank clock 512 2 true) :=
  ⟨sample.row.panel,sample.row.from_blank⟩

end Horizontal
end AtlasFrontier.Short.Through576
