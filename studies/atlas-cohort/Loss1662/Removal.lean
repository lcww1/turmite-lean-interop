import Loss1662.Classify

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TwoWait (Common Waiting)
variable {s : Span} {T i m : Nat} {z : Cell} (c : Entry T) (stable : s.stable) (atS : s.Has i)
variable (f : Facts s) (n : 2 ≤ s.ms.length)
include c stable atS f n

theorem family {chosen : Nat → Prop}
    (only : ∀ m, chosen m → Waiting (T+i) m) :
    TwoWait.Survives T i chosen z ↔
      z ∈ s.shared ∧ ∀ m, chosen m → s.test z (min m 67) := by
  rw [TwoWait.Survives,common c stable atS f n]
  refine and_congr_right fun h => forall_congr' fun m => ?_
  exact forall_congr' fun g => (waitTest c stable atS f n h (only m g)).symm

theorem removes : Removes T i m ↔ 0 < m ∧ min m 67 ∈ s.cuts := by
  have eq {z : Cell} (a : z ∈ s.shared) := (common c stable atS f n).mpr a
  rw [Removes,f.cuts]
  split
  next empty =>
    have no : ¬∃ z, Common T i z := by
      rintro ⟨z,h⟩
      have := (common c stable atS f n).mp h
      simp [List.isEmpty_iff.mp empty] at this
    simp [no]
  next ne =>
    rw [List.mem_filter,List.all_eq_true]
    constructor
    · rintro ⟨wait,_,h⟩
      obtain ⟨p,g⟩ := (times stable atS c.toArrivalWithMarks).mp wait
      refine ⟨p,g,fun z a => ?_⟩
      simp only [Bool.not_eq_true',Bool.eq_false_iff]
      exact fun t => h ⟨z,eq a,(waitTest c stable atS f n a wait).mp t⟩
    rintro ⟨p,g,h⟩
    have wait := (times stable atS c.toArrivalWithMarks).mpr ⟨p,g⟩
    obtain ⟨z,a⟩ := List.exists_mem_of_ne_nil s.shared fun e => ne (by simp [e])
    refine ⟨wait,⟨z,eq a⟩,?_⟩
    rintro ⟨v,b,t⟩
    have u := (common c stable atS f n).mp b
    have r := (waitTest c stable atS f n u wait).mpr t
    have := h v u; simp [r] at this

theorem lost :
    Loss T i ↔ s.shared ≠ [] ∧ s.kept = [] := by
  have yes (l : List Cell) : (∃ z, z ∈ l) ↔ l ≠ [] :=
    ⟨by rintro ⟨_,h⟩ rfl;contradiction,List.exists_mem_of_ne_nil _⟩
  simp only [Loss,← constant stable atS,n,true_and,common c stable atS f n,
    explains c stable atS f n,yes,Decidable.not_not]

theorem infinite (first : s.lo < 18688) (exists_site : s.shared ≠ []) (hm : 67 ≤ m) :
    Removes T i m ↔ ∀ z ∈ s.shared, phase T z = 0 := by
  obtain ⟨z,a⟩ := List.exists_mem_of_ne_nil _ exists_site
  have w : Waiting (T+i) m := by
    rw [times stable atS c.toArrivalWithMarks,Nat.min_eq_right (by omega),
      Span.waits,List.mem_filter,decide_eq_true_eq]
    exact ⟨by omega,by decide,first⟩
  constructor
  · rintro ⟨_,_,h⟩ v b
    apply Classical.byContradiction; intro nz
    exact h ⟨v,(common c stable atS f n).mpr b,(eventual c stable atS f n b hm).mpr nz⟩
  intro u
  refine ⟨w,⟨_,(common c stable atS f n).mpr a⟩,?_⟩
  rintro ⟨v,b,t⟩
  have r := (common c stable atS f n).mp b
  exact (eventual c stable atS f n r hm).mp t (u _ r)

end AtlasFrontier.LastFailure.Loss1662
