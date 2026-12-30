import Short38.Pair
import Short38.Batch5
import Short38.Batch7

/-! The additional 38 blank-board proofs and an exact decomposition of
the rectangle-run deficit in the combined sample of 100. -/
namespace AtlasFrontier.Short38
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Short62 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] orbit

def more := first22 ++ block5 ++ block6 ++ block7
def hundred := Short62.all ++ more

theorem census : uniqueWords more ∧
    count more = ⟨38,356912,29882,781,798,20,5,18,23,1⟩ ∧
    (more.all fun r => decide (5000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 15000 ∧
      r.c.delay ≤ 1756 ∧ r.c.obs ≤ r.c.pos+1+847)) = true ∧
    (more.countP fun r => r.c.obs+r.c.lag ≤ 10000) = 22 ∧
    (more.map fun r => r.c.delay).sum = 6589 := by decide +kernel

theorem combined : uniqueWords hundred ∧
    count hundred = ⟨100,493266,49762,1666,1716,59,21,49,52,3⟩ ∧
    (hundred.countP fun r => r.contains) = 59 ∧
    hundred.countP extra = 20 ∧
    (hundred.map fun r => r.c.delay).sum = 11421 := by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LLRRRLRRRRLRRRLR.band.word s q v) ↔ 8655 ≤ s :=
  LLRRRLRRRRLRRRLR.proved.any_rectangle s

theorem exceptions : hundred.filter candidate =
    [LLLLRRLRRRL.result,LLRRRLRLLRLLRR.result,LLRRRLRLLRRLRR.result,
     LLLRRLRLLLRLRL.result,LRRLRLRRRLLLL.result,LLRRRLRLLRRLLR.result,
     LLLRRRLLLLRRLLRL.result] := by rfl

theorem wraps {r : Record} (mem : r ∈ hundred) : Matches r := by
  cases c : candidate r with
  | false => exact routine c
  | true =>
    have h := List.mem_filter.mpr ⟨mem,c⟩
    rw [exceptions] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact seam_LLLLRRLRRRL
    · exact seam_LLRRRLRLLRLLRR
    · exact seam_LLRRRLRLLRRLRR
    · exact seam_LLLRRLRLLLRLRL
    · exact seam_LRRLRLRRRLLLL
    · exact seam_LLRRRLRLLRRLLR
    · exact seam_LLLRRRLLLLRRLLRL

def distribution (a b : Nat) :=
  hundred.countP fun r => wrap r == a && pairedCount r == b

theorem deficits :
    distribution 0 0 = 52 ∧ distribution 1 0 = 40 ∧
    distribution 0 1 = 6 ∧ distribution 0 2 = 1 ∧ distribution 1 1 = 1 ∧
    (hundred.map wrap).sum = 41 ∧ (hundred.map pairedCount).sum = 9 ∧
    ((hundred.filter fun r => decide (r.c.boxes + 1 < r.c.cap)).map fun r => r.c.spelling)
      = ["LLLRRRLLLLRRLLRL","LLRRLRLRRLL"] := by decide +kernel

theorem mixed : (hundred.filter fun r => wrap r == 1 && 0 < pairedCount r) =
    [LLRRLRLRRLL.result] := by rfl

variable {r : Record} {f : Nat → Panel}

theorem breakdown (mem : r ∈ hundred) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  have a := wraps mem f h
  have := h.balance
  unfold pairedCount
  exact ⟨a,by omega⟩

private theorem grows {a b : Nat} (le : a ≤ b) :
    doubles r.c.word r.c.obs r.c.lag f a ≤ doubles r.c.word r.c.obs r.c.lag f b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [doubles]; omega

/-- On this roster no simultaneous exit and entry occurs at the wrap.
This does not follow from the score identity on its own. -/
theorem interior (mem : r ∈ hundred) (h : Windows r f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r := by
  obtain ⟨a,b⟩ := breakdown mem h
  have pos := r.proof.positive
  have top := grows (r := r) (f := f) (show r.c.lag-1 ≤ r.c.lag by omega)
  by_cases zero : pairedCount r = 0
  · omega
  by_cases out : wrap r = 1
  · have m : r ∈ hundred.filter (fun r => wrap r == 1 && 0 < pairedCount r) :=
      List.mem_filter.mpr ⟨mem,by simp [out, Nat.pos_of_ne_zero zero]⟩
    rw [mixed,List.mem_singleton] at m
    subst r
    have low := grows (r := LLRRLRLRRLL.result) (f := f)
      (show 32+1 ≤ LLRRLRLRRLL.result.c.lag-1 by decide)
    rw [doubles,at32 f h] at low
    have one : pairedCount LLRRLRLRRLL.result = 1 := by decide +kernel
    omega
  have equal : changed (f (r.c.lag-1)) (f r.c.lag) = 0 := by
    rw [a]
    unfold wrap at out ⊢
    split
    · rfl
    · next no => exact False.elim (out (ite_eq_right no))
  have sameBox : f (r.c.lag-1) = f r.c.lag := by
    unfold changed at equal
    split at equal
    · next eq =>
      generalize f (r.c.lag-1) = U, f r.c.lag = V at eq ⊢
      cases U; cases V
      simp only [Panel.mk.injEq]; exact eq
    · contradiction
  have cell := (h (r.c.lag-1) (by omega)).cover 0 pos
  rw [Nat.add_zero,sameBox] at cell
  have last : r.c.lag-1+1 = r.c.lag := by omega
  have recEq := congrArg (doubles r.c.word r.c.obs r.c.lag f) last
  rw [doubles,last,joint,ite_eq_right (fun bad => bad.1 cell),Nat.add_zero] at recEq
  exact recEq.trans b

end AtlasFrontier.Short38
