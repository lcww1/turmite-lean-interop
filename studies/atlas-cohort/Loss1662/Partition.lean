import Loss1662.Verified
import Loss1662.Removal

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def chain : Nat → List Span → Bool
  | a, [] => a == 18688
  | a, s::ss => decide (a = s.lo ∧ s.lo < s.stop) && chain s.stop ss

theorem partition : chain 1270 book := by decide +kernel

theorem cover {a i : Nat} {ss : List Span} (ok : chain a ss) (l : a ≤ i) (u : i < 18688) :
    ∃ s ∈ ss, s.Has i := by
  induction ss generalizing a with
  | nil => simp [chain] at ok;omega
  | cons s ss ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases e : i < s.stop
    · exact ⟨s,List.mem_cons_self,by unfold Span.Has;omega⟩
    obtain ⟨r,mem,h⟩ := ih ok.2 (by omega)
    exact ⟨r,List.mem_cons_of_mem _ mem,h⟩

def total (p : Span → Bool) (ss : List Span := book) : Nat :=
  (ss.map fun s => if p s then s.stop-s.lo else 0).sum

private theorem count {a : Nat} {ss : List Span} (ok : chain a ss) (p : Span → Bool)
    (pred : Nat → Bool) (agree : ∀ s ∈ ss, ∀ i, s.Has i → pred i = p s) :
    a ≤ 18688 ∧ (List.range' a (18688-a)).countP pred = total p ss := by
  induction ss generalizing a with
  | nil => simp [chain] at ok; simp [ok,total]
  | cons s ss ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨stop,tail⟩ := ih ok.2 (fun r mem => agree r (List.mem_cons_of_mem s mem))
    have same (i) (mem : i ∈ List.range' a (s.stop-a)) : pred i = p s :=
      agree s List.mem_cons_self _ (by rw [List.mem_range'_1] at mem; unfold Span.Has;omega)
    have cut : List.range' a (18688-a) =
        List.range' a (s.stop-a) ++ List.range' s.stop (18688-s.stop) := by
      have t := List.range'_append_1 (s:=a) (m:=s.stop-a) (n:=18688-s.stop)
      rwa [show a+(s.stop-a) = s.stop by omega,show s.stop-a+(18688-s.stop) = 18688-a by omega,
        eq_comm] at t
    refine ⟨by omega,?_⟩
    rw [cut,List.countP_append,tail]
    simp only [total,List.map_cons,List.sum_cons]
    split
    next h =>
      rw [List.countP_eq_length.mpr (fun i m => (same i m).trans h),List.length_range',ok.1.1]
    next h => rw [List.countP_eq_zero.mpr (fun i m e => h ((same i m).symm.trans e))]

/-- Turn a weighted sum over the 267 records into the number of
individual offsets satisfying a mathematical predicate. -/
theorem census (p : Span → Bool) (pred : Nat → Bool)
    (agree : ∀ s ∈ book, ∀ i, s.Has i → pred i = p s) :
    (List.range' 1270 17418).countP pred = total p :=
  (count partition p pred agree).2

theorem locate {i : Nat} (many : 2 ≤ (live i).length) :
    ∃ s ∈ book, s.Has i ∧ 2 ≤ s.ms.length := by
  have h : live i ≠ [] := by intro e;simp [e] at many
  obtain ⟨m,mem⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨pos,f⟩ := (listed i m).mp mem
  have b := TurmiteInterop.Interruptions.bounds (interval_bounds pos) f
  have first : 1270 ≤ initialWait m := by unfold initialWait firstPass; repeat' first | decide | split
  obtain ⟨s,ms,a⟩ := cover partition (by omega : 1270 ≤ i) b.2
  exact ⟨s,ms,a,by rwa [constant (validated ms).1 a]⟩

end AtlasFrontier.LastFailure.Loss1662
