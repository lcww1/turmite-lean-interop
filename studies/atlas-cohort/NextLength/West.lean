import NextLength.Minimum
import NextLength.Length1168
import NextLength.Fixed1168
import NextLength.LRLRLRRRRLLRLRL

/-! Apply the length-filtered count test and the independent forced-site
argument to the certified blank walk. -/
namespace AtlasFrontier.NextLength.LRLRLRRRRLLRLRL
open Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem readings : Checked entry Length.trial Length.groups 5 :=
  Length.probes rfl rfl seg8463968 seg8465136

/-- Exact minimum number of cells under the full hull-cover convention. -/
theorem optimal : Feasible entry 5 ∧ ∀ n, Feasible entry n → 5 ≤ n := by
  refine ⟨⟨Length.trial, Length.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, readings⟩, ?_⟩
  intro n h
  exact Axis.filtered .west (h := 4) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

/-- Exact cost for the separate proof using a known singleton. -/
theorem anchor_optimal : Anchored entry 2 ∧ ∀ n, Anchored entry n → 2 ≤ n := by
  refine ⟨anchored rfl rfl seg8463968 seg8465136 summary, ?_⟩
  intro n h
  exact Anchored.one_test .west (d := 8) h (by decide +kernel) (by decide +kernel)
    (by decide)

theorem count_period (n : Nat) :
    Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  Length.from_probes rfl rfl seg8463968 seg8465136 n

theorem levels : Levels (plan entry) (-1,0) 8 8 8 :=
  spectrum rfl rfl seg8463968 seg8465136 summary

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (-1,0) a b c) :
    a = 8 :=
  Nat.dvd_antisymm ((h.counts 8).mp ((count_period 8).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.NextLength.LRLRLRRRRLLRLRL
