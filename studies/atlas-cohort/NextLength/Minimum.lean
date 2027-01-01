import NextLength.Axis

/-! Lower bounds for any comparison list in the full-hull model. -/
namespace AtlasFrontier.NextLength.Axis
open TurmiteInterop Short2000.Triple Short1600.Spatial ByLength
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- If both span and lag are even, a surviving half-span test costs at
least one cell per half span along the relevant side of the hull. -/
theorem filtered (ax : Axis) {r : Short16.Entry} {h n : Nat} (ok : Feasible r n)
    (step : direction r.c.drift = ax.vector 1) (size : span r.c.drift = h*2)
    (drift : r.c.drift = ax.vector ((h*2 : Nat) : Int)) (pos : 0 < h)
    (even : 2 ∣ r.c.lag) : ax.extent r.box / h ≤ n := by
  obtain ⟨t,qs,direction,span,enough,tests⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,cost⟩ := ax.charge tests enough (direction.trans step)
    (span.trans size) drift (h := h) (by omega) (Nat.dvd_mul_right _ _)
    (Nat.mul_dvd_mul_left h even)
  exact cost rfl

/-- Two divisor tests whose common multiples are full spans cannot
use the same two classes. Every required class costs at least the
number of complete spans fitting along the drift axis. -/
theorem unfiltered (ax : Axis) {r : Short16.Entry} {d h j n : Nat} (ok : Pairwise r n)
    (step : direction r.c.drift = ax.vector 1) (size : span r.c.drift = d)
    (drift : r.c.drift = ax.vector d)
    (h₁ : h < d) (h₂ : h ∣ d) (j₁ : j < d) (j₂ : j ∣ d)
    (joint : ∀ z : Int, (h : Int) ∣ z → (j : Int) ∣ z → (d : Int) ∣ z) :
    3 * (ax.extent r.box / d) ≤ n := by
  obtain ⟨t,qs,direction,span,check,tests⟩ := ok
  have enough : Sample418.enough 0 t = true := by
    simpa [Trial.check,Sample418.enough] using check
  have charge (k : Nat) := ax.charge (h := k) tests enough (direction.trans step)
    (span.trans size) drift
  obtain ⟨a,ha,b,hb,la,lb,half,neq,_⟩ := charge h h₁ h₂ (by simp)
  obtain ⟨u,hu,v,hv,lu,lv,other,different,_⟩ := charge j j₁ j₂ (by simp)
  apply Classical.byContradiction
  intro small
  have distinct : a ≠ b := by rintro rfl; simp at neq
  have same : u ≠ v := by rintro rfl; simp at different
  have either (x : Query) (hx : x ∈ qs) (lx : ax.extent r.box / d ≤ x.cells.length) :
      x = a ∨ x = b := by
    by_cases xa : x = a
    · exact Or.inl xa
    by_cases xb : x = b
    · exact Or.inr xb
    have := tests.cost_three ha hb hx distinct (Ne.symm xa) (Ne.symm xb)
    omega
  apply neq
  apply joint _ half
  rcases either u hu lu with left | left <;>
    rcases either v hv lv with right | right <;> rw [left,right] at other
  · exact False.elim (same (left.trans right.symm))
  · exact other
  · rw [← Int.neg_sub]; exact Int.dvd_neg.mpr other
  · exact False.elim (same (left.trans right.symm))

end AtlasFrontier.NextLength.Axis
