import ByLength.Geometry

/-! Fix the primitive direction and span of the actual drift. Quantify
over arbitrary finite trials passing the length-filtered criterion. -/
namespace AtlasFrontier.ByLength
open Short2000.Triple Short1600.Spatial
set_option autoImplicit false

def Feasible (r : Short16.Entry) (n : Nat) : Prop :=
  ∃ (t : Trial) (qs : List Query), t.step = direction r.c.drift ∧
    t.span = span r.c.drift ∧ Sample418.enough r.c.lag t = true ∧ Checked r t qs n

theorem Feasible.diagonal {r : Short16.Entry} {n : Nat}
    (h : Feasible r n) (lag : r.c.lag = 22280) (drift : r.c.drift = (42,-42))
    (box : r.box = ⟨82,-281,91,81⟩) (clear : ∀ i < r.c.lag, ClearCorners (site r i)) :
    2 ≤ n := by
  obtain ⟨t,qs,step,size,enough,ok⟩ := h
  rw [drift] at step size
  exact diagonal_limit ok enough (size.trans (by decide)) (step.trans (by decide))
    lag drift box clear

theorem Feasible.west {r : Short16.Entry} {n : Nat}
    (h : Feasible r n) (lag : r.c.lag = 780) (drift : r.c.drift = (-8,0))
    (box : r.box = ⟨-279,-97,26,16⟩) :
    6 ≤ n := by
  obtain ⟨t,qs,step,size,enough,ok⟩ := h
  rw [drift] at step size
  exact west_limit ok enough (size.trans (by decide)) (step.trans (by decide)) lag drift box

end AtlasFrontier.ByLength
