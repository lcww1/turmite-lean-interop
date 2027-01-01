import NextLength
import NextLength.Original2632
import NextLength.Cheaper2632
import NextLength.Original1168
import NextLength.Cheaper1168

/-! Controls. The three methods query the same pair of certified endpoint boards.
Budget counts distinct physical cells with one symbol per endpoint. -/
namespace AtlasFrontier.NextLength
open Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace LLRRLRRRLRLLL

theorem costs :
    Checked entry Original.trial Original.groups 12 ∧
    Checked entry Cheaper.trial Cheaper.groups 9 ∧
    Checked entry Length.trial Length.groups 6 ∧
    (Original.trial.probes.length, Cheaper.trial.probes.length,
      Length.trial.probes.length) = (2,2,1) :=
  ⟨Original.probes rfl rfl seg6808537 seg6811169,
   Cheaper.probes rfl rfl seg6808537 seg6811169, readings, by decide +kernel⟩

theorem original_count (n : Nat) : Along (plan entry) (0,-1) n ↔ 12 ∣ n :=
  Original.from_probes rfl rfl seg6808537 seg6811169 n

theorem cheaper_count (n : Nat) : Along (plan entry) (0,-1) n ↔ 12 ∣ n :=
  Cheaper.from_probes rfl rfl seg6808537 seg6811169 n

theorem pairwise_optimal : Pairwise entry 9 ∧ ∀ n, Pairwise entry n → 9 ≤ n := by
  refine ⟨⟨Cheaper.trial, Cheaper.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, costs.2.1⟩, ?_⟩
  intro n h
  exact Axis.unfiltered .south (d := 12) (h := 6) (j := 4) h
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by intro z a b; omega)

end LLRRLRRRLRLLL

namespace LRLRLRRRRLLRLRL

theorem costs :
    Checked entry Original.trial Original.groups 6 ∧
    Checked entry Cheaper.trial Cheaper.groups 5 ∧
    Checked entry Length.trial Length.groups 5 ∧
    (Original.trial.probes.length, Cheaper.trial.probes.length,
      Length.trial.probes.length) = (1,1,1) :=
  ⟨Original.probes rfl rfl seg8463968 seg8465136,
   Cheaper.probes rfl rfl seg8463968 seg8465136, readings, by decide +kernel⟩

theorem original_count (n : Nat) : Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  Original.from_probes rfl rfl seg8463968 seg8465136 n

theorem cheaper_count (n : Nat) : Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  Cheaper.from_probes rfl rfl seg8463968 seg8465136 n

theorem pairwise_optimal : Pairwise entry 5 ∧ ∀ n, Pairwise entry n → 5 ≤ n := by
  refine ⟨⟨Cheaper.trial, Cheaper.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, costs.2.1⟩, ?_⟩
  intro n h
  exact optimal.2 n h.feasible

end LRLRLRRRRLLRLRL

end AtlasFrontier.NextLength
