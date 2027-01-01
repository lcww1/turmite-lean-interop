import Sample418.Corners
import Short3000.Exceptional

/-! All premises discharged by the period-224 replay. -/
namespace AtlasFrontier.Sample418
open Short3000.LLRLRRLRLLLRR Corners TurmiteLean
set_option autoImplicit false

theorem source224 : Facts := ⟨solver,schedule,fun hm le yes => downward hm le yes⟩

theorem each_start (i : Nat) (hi : i < 2409) : ∃ z, AllFailed i z :=
  throughout source224 hi

theorem all_interruptions (i m : Nat) :
    m ∈ List.range' (ceiling i+1) (count i) ↔
      0 < m ∧ TurmiteInterop.Interrupted (Test m) (2855905+i) := listed source224 i m

theorem waits {i m : Nat} (hit : TurmiteInterop.Interrupted (Test m) (2855905+i))
    (hm : 0 < m) (z : Cell) : Common i z ↔ AllFailed i z := (holds source224 hit hm z).1

theorem four_corners {i : Nat} (h : Peak i) (z : Cell) :
    (Common i z ↔ z = corner i) ∧ (AllFailed i z ↔ z = corner i) :=
  exact_corner source224 h z

end AtlasFrontier.Sample418
