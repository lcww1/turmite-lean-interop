import Sample403.Eight
import Short2500Wide.LLRLRRLLRLLLLLL

/-! Eight endpoint comparisons anchor the count period of a
790488-move block without an additional traversal. -/
namespace AtlasFrontier.Sample403
open TurmiteInterop Short2000.Triple Short2500Wide.LLRLRRLLRLLLLLL
set_option autoImplicit false
set_option maxRecDepth 65536

theorem count_period (n : Nat) :
    Along (plan entry) (-1,1) n ↔ 420 ∣ n :=
  by_residues (p:=plan entry) (r:=test420) rfl
    (List.all_eq_true.mp checked.2.2.2.1 test420 (List.getElem_mem _)) 15
    (probes rfl rfl seg1299436 seg2089924) n

theorem no_count_drop {a b c : Nat} (h : Levels (plan entry) (-1,1) a b c) :
    a = 420 :=
  Nat.dvd_antisymm ((h.counts 420).mp ((count_period 420).mpr (Nat.dvd_refl _)))
    ((count_period a).mp ((h.counts a).mpr (Nat.dvd_refl _)))

end AtlasFrontier.Sample403
