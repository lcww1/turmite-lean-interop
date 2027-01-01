import ByLength.Model
import ByLength.Corners
import ByLength.Length22280
import ByLength.Fixed22280
import ByLength.LLLRRRLLRRRLRLRR

/-! Apply the length-filtered count test and the independent forced-site
argument to the certified blank walk. -/
namespace AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR
open Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem readings : Checked entry Length.trial Length.groups 2 :=
  Length.probes rfl rfl seg5359050 seg5381330

/-- Exact minimum number of cells under the full hull-cover convention. -/
theorem optimal : Feasible entry 2 ∧ ∀ n, Feasible entry n → 2 ≤ n := by
  refine ⟨⟨Length.trial, Length.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, readings⟩, ?_⟩
  intro n h
  exact h.diagonal rfl rfl rfl (clear_corners rfl summary.2.1)

theorem count_period (n : Nat) :
    Along (plan entry) (1,-1) n ↔ 42 ∣ n :=
  Length.from_probes rfl rfl seg5359050 seg5381330 n

theorem levels : Levels (plan entry) (1,-1) 42 42 42 :=
  spectrum rfl rfl seg5359050 seg5381330 summary

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (1,-1) a b c) :
    a = 42 :=
  Nat.dvd_antisymm ((h.counts 42).mp ((count_period 42).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR
