import ByLength
import ByLength.Pairwise
import ByLength.Original22280
import ByLength.Cheaper22280
import ByLength.Original780
import ByLength.Cheaper780

/-! Controls. The three methods query the same pair of certified endpoint boards.
Budget counts distinct physical cells with one symbol per endpoint. -/
namespace AtlasFrontier.ByLength
open Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace LLLRRRLLRRRLRLRR

theorem costs :
    Checked entry Original.trial Original.groups 8 ∧
    Checked entry Cheaper.trial Cheaper.groups 3 ∧
    Checked entry Length.trial Length.groups 2 ∧
    (Original.trial.probes.length, Cheaper.trial.probes.length,
      Length.trial.probes.length) = (3,3,1) :=
  ⟨Original.probes rfl rfl seg5359050 seg5381330,
   Cheaper.probes rfl rfl seg5359050 seg5381330, readings, by decide +kernel⟩

theorem original_count (n : Nat) : Along (plan entry) (1,-1) n ↔ 42 ∣ n :=
  Original.from_probes rfl rfl seg5359050 seg5381330 n

theorem cheaper_count (n : Nat) : Along (plan entry) (1,-1) n ↔ 42 ∣ n :=
  Cheaper.from_probes rfl rfl seg5359050 seg5381330 n

theorem pairwise_optimal : Pairwise entry 3 ∧ ∀ n, Pairwise entry n → 3 ≤ n := by
  refine ⟨⟨Cheaper.trial, Cheaper.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, costs.2.1⟩, ?_⟩
  intro n h
  exact h.diagonal rfl rfl (clear_corners rfl summary.2.1)

end LLLRRRLLRRRLRLRR

namespace LRLRLRRLLRLLLRRR

theorem costs :
    Checked entry Original.trial Original.groups 6 ∧
    Checked entry Cheaper.trial Cheaper.groups 6 ∧
    Checked entry Length.trial Length.groups 6 ∧
    (Original.trial.probes.length, Cheaper.trial.probes.length,
      Length.trial.probes.length) = (1,1,1) :=
  ⟨Original.probes rfl rfl seg5674587 seg5675367,
   Cheaper.probes rfl rfl seg5674587 seg5675367, readings, by decide +kernel⟩

theorem original_count (n : Nat) : Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  Original.from_probes rfl rfl seg5674587 seg5675367 n

theorem cheaper_count (n : Nat) : Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  Cheaper.from_probes rfl rfl seg5674587 seg5675367 n

theorem pairwise_optimal : Pairwise entry 6 ∧ ∀ n, Pairwise entry n → 6 ≤ n := by
  refine ⟨⟨Cheaper.trial, Cheaper.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, costs.2.1⟩, ?_⟩
  intro n h
  exact optimal.2 n h.feasible

end LRLRLRRLLRLLLRRR

end AtlasFrontier.ByLength
