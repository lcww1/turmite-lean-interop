import ByLength.Model
import ByLength.Length780
import ByLength.Fixed780
import ByLength.LRLRLRRLLRLLLRRR

/-! Apply the length-filtered count test and the independent forced-site
argument to the certified blank walk. -/
namespace AtlasFrontier.ByLength.LRLRLRRLLRLLLRRR
open Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem readings : Checked entry Length.trial Length.groups 6 :=
  Length.probes rfl rfl seg5674587 seg5675367

/-- Exact minimum number of cells under the full hull-cover convention. -/
theorem optimal : Feasible entry 6 ∧ ∀ n, Feasible entry n → 6 ≤ n := by
  refine ⟨⟨Length.trial, Length.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, readings⟩, ?_⟩
  intro n h
  exact h.west rfl rfl rfl

theorem count_period (n : Nat) :
    Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  Length.from_probes rfl rfl seg5674587 seg5675367 n

theorem levels : Levels (plan entry) (-1,0) 8 8 8 :=
  spectrum rfl rfl seg5674587 seg5675367 summary

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (-1,0) a b c) :
    a = 8 :=
  Nat.dvd_antisymm ((h.counts 8).mp ((count_period 8).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.ByLength.LRLRLRRLLRLLLRRR
