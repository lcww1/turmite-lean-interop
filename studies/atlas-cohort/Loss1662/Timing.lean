import Loss1662.Record

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TurmiteInterop.Interruptions
open TwoWait (Waiting Common)
variable {s : Span} {T i m : Nat} (stable : s.stable) (atS : s.Has i)

theorem waiting (c : ArrivalWithMarks T) :
    Waiting (T+i) m ↔ 0 < m ∧ i < initialWait m := by
  constructor
  · rintro ⟨pos,h⟩
    refine ⟨pos,Nat.lt_of_not_ge fun le => h (T+initialWait m) (by omega) ?_⟩
    refine (multiples c _ _ pos).mpr ⟨Nat.le_refl _,?_⟩
    cases hit : contains (pauses m) (initialWait m) with
    | false => rfl
    | true => have := bounds (interval_bounds pos) hit; omega
  · rintro ⟨pos,h⟩
    exact ⟨pos, fun t ht good => by have := ((fixed c _ _ pos).mp good).1; omega⟩

theorem interrupt (c : ArrivalWithMarks T) :
    m ∈ live i ↔ 0 < m ∧ TurmiteInterop.Interrupted (TwoWait.test m) (T+i) := by
  rw [listed]
  apply and_congr_right
  intro h
  rw [show TurmiteInterop.Interrupted (TwoWait.test m) (T+i) ↔ _ from
    interrupted_at c (T+i) m h,Nat.add_sub_cancel_left]
  simp

include stable atS

theorem constant : s.ms = live i := by
  simp only [Span.stable,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at stable
  rw [stable.1.1.1.2]
  unfold live active
  apply List.filter_congr
  intro m mem
  rw [Bool.eq_iff_iff,contains_iff,contains_iff]
  have a := stable.1.1.2 m mem
  unfold Span.Has at atS
  constructor <;> rintro ⟨e,he,h,g⟩ <;> exact ⟨e,he,by have := a e he;omega⟩

theorem membership (pos : 0 < m) :
    min m 67 ∈ s.waits ↔ i < initialWait m := by
  simp only [Span.stable,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at stable
  have a := stable.1.2 (key m)
    (List.mem_range'.mpr ⟨key m-1,by unfold key;omega,by unfold key;omega⟩)
  rw [Span.waits,List.mem_filter,decide_eq_true_eq,initialWait,
    show key (min m 67) = key m by unfold key;omega]
  have mem : min m 67 ∈ List.range' 1 67 :=
    List.mem_range'.mpr ⟨min m 67-1,by omega,by omega⟩
  unfold Span.Has at atS
  unfold initialWait
  exact ⟨fun h => by omega,fun h => ⟨mem,by omega⟩⟩

theorem times (c : ArrivalWithMarks T) :
    Waiting (T+i) m ↔ 0 < m ∧ min m 67 ∈ s.waits := by
  rw [waiting c]
  exact and_congr_right fun h => (membership stable atS h).symm

theorem edges (c : ArrivalWithMarks T) :
    axis.Edges band.word (T+i) 260 s.H s.L := by
  have all : ((List.range 260).all fun j =>
      plan.any fun g => decide (g.lo ≤ j ∧ j < g.stop)) = true := by decide +kernel
  obtain ⟨g,mem,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _
    (List.mem_range.mpr (Nat.mod_lt i (by decide : 0 < 260))))
  obtain ⟨l,r⟩ := of_decide_eq_true h
  have b := (Diagonal.edges (a:=axis) (solver c).phase.positive ((solver c).hulls g mem _ l r)).later
    (fun t ht => (solver c).tail.tr t (by omega)) (i/260)
  rw [Nat.add_assoc,Nat.mod_add_div] at b
  simp only [Span.stable,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at stable
  unfold Span.Has at atS
  have e := stable.2 (i/260)
    (List.mem_range'.mpr ⟨i/260-s.lo/260,by omega,by omega⟩) g mem
  rcases e with no|no|⟨a,d⟩
  · omega
  · omega
  rwa [a,d] at b

theorem late : T+1270 ≤ T+i := by
  simp only [Span.stable,Bool.and_eq_true,decide_eq_true_eq] at stable
  unfold Span.Has at atS
  omega

end AtlasFrontier.LastFailure.Loss1662
