import Sample427.Contrast
import Short3500.Exceptional

/-! All premises discharged by the period-232 replay. -/
namespace AtlasFrontier.Sample427
open Short3500.LLRLRRLLLRLRR Corners TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

theorem source232 : Facts := ⟨solver,schedule,fun hm le yes => downward hm le yes⟩

theorem each_start (i : Nat) (hi : i < 1030) : ∃ z, AllFailed i z :=
  throughout source232 hi

theorem all_interruptions (i m : Nat) :
    m ∈ List.range' (ceiling i+1) (count i) ↔
      0 < m ∧ TurmiteInterop.Interrupted (Test m) (3242097+i) := listed source232 i m

theorem waits {i m : Nat} (hit : TurmiteInterop.Interrupted (Test m) (3242097+i))
    (hm : 0 < m) (z : Cell) : Common i z ↔ AllFailed i z := (holds source232 hit hm z).1

theorem two_corners {i : Nat} (h : Peak i) (z : Cell) :
    (Common i z ↔ z = corner i) ∧ (AllFailed i z ↔ z = corner i) :=
  exact_corner source232 h z

theorem geometry {i : Nat} (h : Peak i) :
    SE band.word (3242097+i) (232*24) (corner i) ∧
    ∀ t, 3242097 ≤ t → (orbit band.word t).cell ≠ corner i :=
  negative source232 h

theorem peak_shift {i : Nat} (h : 524 ≤ i ∧ i < 566) :
    corner (i+232) = shift (-2,-2) 1 (corner i) ∧
    corner (i+232) ≠ corner i := Corners.change source232 h

theorem no_fixed : ¬ ∃ z, ∀ i, Peak i → Common i z := Corners.no_fixed source232

end AtlasFrontier.Sample427
