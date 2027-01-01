import Grouped.West
import Grouped.LRLRLRRLLLRLRRRR

/-! Apply both residue arguments to the certified blank walk. -/
namespace AtlasFrontier.Grouped.LRLRLRRLLLRLRRRR
open Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem count_period (n : Nat) :
    Along (plan entry) (-1,0) n ↔ 8 ∣ n :=
  from_probes rfl rfl seg4394004 seg4394916 n

theorem levels : Levels (plan entry) (-1,0) 8 8 8 :=
  spectrum rfl rfl seg4394004 seg4394916 summary

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (-1,0) a b c) :
    a = 8 :=
  Nat.dvd_antisymm ((h.counts 8).mp ((count_period 8).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.Grouped.LRLRLRRLLLRLRRRR
