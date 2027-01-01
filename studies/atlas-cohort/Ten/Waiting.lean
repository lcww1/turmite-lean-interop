import Ten.Starts
import Ten.Depth

/-!
# Do the same cells explain tests still waiting for their first success?

At a start with an interruption, a cell shared by all interruptions
also witnesses every failure iff at least one full period has elapsed. In the
first period multiplier three rules out every possible candidate.
-/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def EveryFailure (i : Nat) (z : Cell) : Prop :=
  ∀ m, 0 < m → ¬ Good band.word (9620165+i) (172*m) (drift m) → Unequal i m z

/-- This check only needs the shared cells. At m ≥ 25 every translated
partner is beyond the support and the original box keeps growing. -/
def checkWaiting (s : Slice) : Bool :=
  s.data.common.all fun z =>
    if s.lo < 172 then
      decide (s.stop ≤ 172 ∧ z ∉ sites (box s.lo) 3)
    else
      decide (z.1 ≤ 136 ∧ (box s.lo).1 ≤ z.1 ∧ z.1-z.2 ≤ 187 ∧ ink z ≠ 0) &&
      (List.range 25).all fun k => decide (s.lo < initialWait (k+1) →
        z.2 ≤ top (box s.lo) (k+1) ∧ ink (next (k+1) z) = 0)

theorem waiting_checked : census.all checkWaiting = true := by decide +kernel

variable {i m : Nat} {z : Cell}

theorem contained (nonempty : live i ≠ []) (h : Common i z) :
    ∃ s ∈ census, i ∈ s.times ∧ box i = box s.lo ∧ z ∈ s.data.common := by
  have bound : i < 3096 := Nat.lt_of_not_ge (fun hi => nonempty (ended hi))
  obtain ⟨s,mem,t,_,eq,_⟩ := locate bound
  have ok := List.all_eq_true.mp verified_census _ mem
  simp only [Slice.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨s,mem,t,(ok.1 i t).1,?_⟩
  rw [← eq]
  exact (common_iff solver seg9620165 nonempty z).mp h

theorem waiting_clash (nonempty : live i ≠ []) (late : 172 ≤ i) (h : Common i z)
    (pos : 0 < m) (waits : i < initialWait m) :
    Clash band.word (9620165+i) (172*m) (drift m) 0 z (ink z) 0 := by
  obtain ⟨s,mem,t,boxeq,hz⟩ := contained nonempty h
  obtain ⟨j,hj,hi⟩ := List.mem_range'.mp t
  simp only [Nat.one_mul] at hi
  have valid := List.all_eq_true.mp (List.all_eq_true.mp waiting_checked s mem) z hz
  have later : ¬ s.lo < 172 := by
    intro early
    rw [ite_eq_left early] at valid
    have := (of_decide_eq_true valid).1
    omega
  rw [ite_eq_right later] at valid
  simp only [decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at valid
  obtain ⟨⟨east,west,diag,nz⟩,checked⟩ := valid
  have keypos : 0 < key m := by unfold key; omega
  have test := checked (key m - 1) (List.mem_range.mpr (by unfold key;omega))
  rw [Nat.sub_add_cancel keypos,show initialWait (key m) = initialWait m by
    simp [initialWait,key]] at test
  obtain ⟨north,blank⟩ := test (by omega)
  have height : z.2 ≤ top (box s.lo) m := by
    unfold top at north ⊢
    unfold key at north
    omega
  have zero : ink (next m z) = 0 := by
    by_cases le : m ≤ 25
    · rwa [show key m = m from Nat.min_eq_left le] at blank
    apply after_frame
    have := columns s.lo
    change 136 < z.1 + 1*((m:Int)*2)
    omega
  apply (literal pos solver seg9620165 z).mpr
  refine ⟨(mem_pairs pos z).mpr ?_,rfl,zero⟩
  simp only [hits,List.mem_filter,mem_triangle,bne_iff_ne,boxeq,Nat.zero_mul,Int.natCast_zero,
    Int.zero_mul,Int.add_zero,zero]
  exact ⟨⟨west,east,height,diag⟩,nz⟩

theorem every_failure_iff (nonempty : live i ≠ []) (z : Cell) :
    EveryFailure i z ↔ 172 ≤ i ∧ Common i z := by
  constructor
  · intro all
    have h : Common i z := by
      intro m mem
      obtain ⟨pos,broken⟩ := (listed i m).mp mem
      exact all _ pos (fun good => Bool.noConfusion (broken.symm.trans ((multiples i m pos).mp good).2))
    refine ⟨?_,h⟩
    apply Nat.le_of_not_lt
    intro early
    obtain ⟨s,mem,t,eq,hz⟩ := contained nonempty h
    obtain ⟨j,_,hi⟩ := List.mem_range'.mp t
    have valid := List.all_eq_true.mp (List.all_eq_true.mp waiting_checked s mem) z hz
    rw [ite_eq_left (show s.lo < 172 by omega)] at valid
    have bad := (of_decide_eq_true valid).2
    rw [← eq] at bad
    apply bad
    apply (unequal_iff solver seg9620165 (by decide : 0 < 3) z).mp
    exact all 3 (by decide) (fun g => (Nat.not_le_of_lt early)
      ((multiples i 3 (by decide)).mp g).1)
  · rintro ⟨late,h⟩ m pos fails
    by_cases waits : i < initialWait m
    · exact ⟨_,_,_,waiting_clash nonempty late h pos waits⟩
    apply h m
    apply (listed i m).mpr
    refine ⟨pos,?_⟩
    cases e : TurmiteInterop.Interruptions.contains (pauses m) i with
    | false => exact (fails ((multiples i m pos).mpr ⟨by omega,e⟩)).elim
    | true => rfl

end AtlasFrontier.Ten
