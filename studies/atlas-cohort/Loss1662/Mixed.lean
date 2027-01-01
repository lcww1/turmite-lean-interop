import Loss1662.Physical

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Span.long (s : Span) :=
  strips.any fun b => decide (b.lo ≤ s.lo ∧ s.stop ≤ b.stop ∧ 67 ∈ b.right)

theorem alternatives_checked : (book.all fun s => !s.choice true true ||
    strips.all fun b => decide (b.stop ≤ s.lo ∨ s.stop ≤ b.lo) ||
      if s.long then decide (b.left ≠ [] ∧ 39 ∈ b.right)
      else decide (b.left = [15] ∧ b.right = [25])) = true := by decide +kernel

def ManyPairs (T i : Nat) := ∀ k, ∃ m n, k ≤ n ∧ Pair T i m n
def OnePair (T i : Nat) := ∀ m n, Pair T i m n ↔ (m=15 ∧ n=25) ∨ (m=25 ∧ n=15)
def Mixed (T i : Nat) (long : Bool) :=
  Choice T i true true ∧ if long then ManyPairs T i else OnePair T i

variable {T i : Nat} {s : Span} (c : Entry T)
include c

theorem mixed (mem : s ∈ book) (h : s.Has i) (long : Bool) :
    Mixed T i long ↔ s.choice true true ∧ s.long = long := by
  rw [Mixed,← choices c _ _ mem h]
  apply and_congr_right
  intro choice
  obtain ⟨b,mb,here⟩ := (exactly c).mp choice.1
  have flag := (choices c _ _ mem h).mp choice
  have cert := List.all_eq_true.mp alternatives_checked _ mem
  simp only [flag,Bool.not_true,Bool.false_or,List.all_eq_true] at cert
  have dis : ¬(b.stop ≤ s.lo ∨ s.stop ≤ b.lo) := by
    unfold Span.Has at h;unfold Strip.Has at here;omega
  have test := cert b mb
  rw [decide_eq_false dis,Bool.false_or] at test
  have no (many : ManyPairs T i) (one : OnePair T i) : False := by
    obtain ⟨m,n,u,g⟩ := many 26
    have := (one m n).mp g
    omega
  split at test
  next e =>
    obtain ⟨l,r⟩ := of_decide_eq_true test
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ l
    have a := legal mb
    simp only [Strip.legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
    have u := a.1.1.1.1.1.2 _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hm))))
    have j := (fold_key a.1.2 (m:=m)).mp (by rwa [Nat.min_eq_left u.2])
    have many : ManyPairs T i := fun k => ⟨m,max k 39,by omega,
      (pair_labels c mb here).mpr (.inl ⟨j,by rwa [Nat.min_eq_right (by omega)]⟩)⟩
    cases long
    · exact iff_of_false (no many) (by simp [e])
    exact iff_of_true many e
  next e =>
    obtain ⟨l,r⟩ := of_decide_eq_true test
    have one : OnePair T i := by
      intro m n
      rw [pair_labels c mb here,l,r]
      simp;omega
    cases long
    · exact iff_of_true one (Bool.eq_false_iff.mpr e)
    exact iff_of_false (fun g => no g one) e

theorem mixed_count (long : Bool) :
    num (fun j => Mixed T j long) = total (fun s => s.choice true true && s.long == long) := by
  unfold num
  apply census
  intro s mem j h
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq]
  exact mixed c mem h long

theorem mixed_options :
    num (fun j => Mixed T j true) = 228 ∧ num (fun j => Mixed T j false) = 12 := by
  rw [mixed_count c,mixed_count c]
  decide +kernel

end AtlasFrontier.LastFailure.Loss1662
