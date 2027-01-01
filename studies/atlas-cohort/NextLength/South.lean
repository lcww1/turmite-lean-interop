import NextLength.Minimum
import NextLength.Length2632
import NextLength.Fixed2632
import NextLength.LLRRLRRRLRLLL

/-! Apply the length-filtered count test and the independent forced-site
argument to the certified blank walk. -/
namespace AtlasFrontier.NextLength.LLRRLRRRLRLLL
open Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem readings : Checked entry Length.trial Length.groups 6 :=
  Length.probes rfl rfl seg6808537 seg6811169

/-- Exact minimum number of cells under the full hull-cover convention. -/
theorem optimal : Feasible entry 6 ∧ ∀ n, Feasible entry n → 6 ≤ n := by
  refine ⟨⟨Length.trial, Length.groups, by decide +kernel, by decide +kernel,
    by decide +kernel, readings⟩, ?_⟩
  intro n h
  exact Axis.filtered .south (h := 6) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

/-- Exact cost for the separate proof using a known singleton. -/
theorem anchor_optimal : Anchored entry 6 ∧ ∀ n, Anchored entry n → 6 ≤ n := by
  refine ⟨anchored rfl rfl seg6808537 seg6811169 summary, ?_⟩
  intro n h
  exact Anchored.two_tests .south (d := 12) (h := 6) (j := 4) h
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro k a b; omega)

theorem count_period (n : Nat) :
    Along (plan entry) (0,-1) n ↔ 12 ∣ n :=
  Length.from_probes rfl rfl seg6808537 seg6811169 n

theorem levels : Levels (plan entry) (0,-1) 12 12 12 :=
  spectrum rfl rfl seg6808537 seg6811169 summary

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (0,-1) a b c) :
    a = 12 :=
  Nat.dvd_antisymm ((h.counts 12).mp ((count_period 12).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.NextLength.LLRRLRRRLRLLL
