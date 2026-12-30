import Short62.Proof

/-! Split costly universal checks across declarations. The kernel can reclaim
its reduction cache between chunks. Both concatenations are checked as lists. -/
namespace AtlasFrontier.Short38
set_option autoImplicit false

theorem joinChecks {α : Type} {test : α → Bool} {xs ys : List α}
    (left : xs.all test = true) (right : ys.all test = true) :
    (xs ++ ys).all test = true := by
  simp [List.all_append,left,right]

end AtlasFrontier.Short38
