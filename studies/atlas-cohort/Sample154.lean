import Short25
import GapReturn60

/-! Keep the 151 short paths, two joint wraps and one deliberate gap
selection identifiable. These are counts in this sample only. -/
namespace AtlasFrontier.Sample154
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
open GapReturn60.LLLLLLRRLRRR
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def selected := recordAt blank_prefix
def rows := Short25.rows ++ [selected]

theorem census : uniqueWords rows ∧
    count rows = ⟨154,6479379,93492,2603,2674,97,31,78,87,13⟩ ∧
    (rows.map fun r => r.c.delay).sum = 37110 ∧
    (rows.map wrap).sum = 59 ∧ (rows.map pairedCount).sum = 12 ∧
    (rows.countP fun r => 0 < pairedCount r) = 11 ∧ rows.countP extra = 28 :=
  by decide +kernel

variable {r : Record} {f : Nat → Panel}

theorem balance (mem : r ∈ rows) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with old | one
  · exact Short25.balance old h
  obtain rfl := List.mem_singleton.mp one
  have a := routine (r := selected) (by decide +kernel) f h
  have := h.balance
  unfold pairedCount
  exact ⟨a,by omega⟩

theorem joint_wrap_iff (mem : r ∈ rows) (h : Windows r f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both := by
  rcases List.mem_append.mp mem with old | one
  · exact Short25.joint_wrap_iff old h
  have eq := List.mem_singleton.mp one
  subst r
  have zero := (balance mem h).2.trans (show pairedCount selected = 0 by decide +kernel)
  have pos := selected.proof.positive
  have off := Short25.no_pair (r := selected) zero
    (show selected.c.lag-1 < selected.c.lag by omega)
  rw [show selected.c.lag-1+1 = selected.c.lag by omega] at off
  exact ⟨fun hit => (off hit).elim, fun long =>
    (Short25.joint_wrap_iff (List.mem_append_right _ long) h).mpr long⟩

end AtlasFrontier.Sample154
