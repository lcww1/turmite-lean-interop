import Grouped.Diagonal
import Grouped.LLLLRLLLRRLRRLLL

/-! Apply both residue arguments to the certified blank walk. -/
namespace AtlasFrontier.Grouped.LLLLRLLLRRLRRLLL
open Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem count_period (n : Nat) :
    Along (plan entry) (1,1) n ↔ 36 ∣ n :=
  from_probes rfl rfl seg4386833 seg4409333 n

theorem levels : Levels (plan entry) (1,1) 36 36 36 :=
  spectrum rfl rfl seg4386833 seg4409333 summary

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (1,1) a b c) :
    a = 36 :=
  Nat.dvd_antisymm ((h.counts 36).mp ((count_period 36).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.Grouped.LLLLRLLLRRLRRLLL
