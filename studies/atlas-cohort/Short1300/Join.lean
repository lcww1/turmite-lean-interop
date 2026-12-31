import LastFailure.Inventory

/-! Join exact departure lists at a proved checkpoint. The right interval
starts at the first departure excluded by the left interval. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false

theorem Path.append {w : Word} {T p q : Nat} {xs ys : List Cell}
    (left : Path w T p xs) (right : Path w (T+p) q ys) :
    Path w T (p+q) (xs ++ ys) := by
  obtain ⟨size,first⟩ := left
  obtain ⟨len,last⟩ := right
  refine ⟨by simp [size,len],?_⟩
  intro i hi
  simp only [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h,first]
  rw [List.getElem_append_right (by omega),last]
  rw [show T+p+(i-xs.length) = T+i by omega]

end AtlasFrontier.LastFailure
