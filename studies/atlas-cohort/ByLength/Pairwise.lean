import ByLength.Model

/-! Excluding every proper divisor by comparisons alone costs an
extra cell in the diagonal walk. The westward price is unchanged. -/
namespace AtlasFrontier.ByLength
open Short2000.Triple Short1600.Spatial
set_option autoImplicit false

def Pairwise (r : Short16.Entry) (n : Nat) : Prop :=
  ∃ (t : Trial) (qs : List Query), t.step = direction r.c.drift ∧
    t.span = span r.c.drift ∧ t.check = true ∧ Checked r t qs n

private theorem weakening {t : Trial} (ok : t.check = true) (p : Nat) :
    Sample418.enough p t = true := by
  rw [Sample418.enough,List.all_eq_true]
  intro i hi
  by_cases passes : i ∣ t.span ∧ t.span ∣ i*p
  · have ans := List.all_eq_true.mp ok i hi
    rw [decide_eq_true passes.1,Bool.not_true,Bool.false_or] at ans
    rw [decide_eq_true passes,Bool.not_true,Bool.false_or]
    exact ans
  · simp [passes]

theorem Pairwise.feasible {r : Short16.Entry} {n : Nat} (h : Pairwise r n) :
    Feasible r n := by
  obtain ⟨t,qs,step,size,check,ok⟩ := h
  exact ⟨t,qs,step,size,weakening check _,ok⟩

/-- A half shift and a third shift both cost two nonempty classes.
The same two classes cannot witness both separations, in either order. -/
theorem Pairwise.diagonal {r : Short16.Entry} {n : Nat}
    (h : Pairwise r n) (drift : r.c.drift = (42,-42)) (box : r.box = ⟨82,-281,91,81⟩)
    (clear : ∀ i < r.c.lag, ClearCorners (site r i)) :
    3 ≤ n := by
  obtain ⟨t,qs,step,size,check,ok⟩ := h
  rw [drift] at step size
  have charge (h : Nat) := diagonal_charge (h := h) (p := 0) ok (weakening check 0)
    (size.trans (by decide)) (step.trans (by decide))
  obtain ⟨a,ha,b,hb,la,lb,_,half⟩ := charge (h := 21) (Or.inl rfl) (by decide) drift box clear
  obtain ⟨u,hu,v,hv,lu,lv,_,third⟩ := charge (h := 14) (Or.inr rfl) (by decide) drift box clear
  apply Classical.byContradiction
  intro small
  have distinct : a ≠ b := by rintro rfl; omega
  have either (x : Query) (hx : x ∈ qs) (lx : 1 ≤ x.cells.length) : x = a ∨ x = b := by
    by_cases xa : x = a
    · exact Or.inl xa
    by_cases xb : x = b
    · exact Or.inr xb
    have := ok.cost_three ha hb hx distinct (Ne.symm xa) (Ne.symm xb)
    omega
  rcases either u hu lu with rfl|rfl <;>
    rcases either v hv lv with rfl|rfl <;> omega

end AtlasFrontier.ByLength
