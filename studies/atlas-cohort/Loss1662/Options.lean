import Loss1662.Main

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Waiting Common)
open GapBlank.Covers

def Pair (T i m n : Nat) :=
  Waiting (T+i) m ∧ Waiting (T+i) n ∧ m ≠ n ∧ ¬ Removes T i m ∧ ¬ Removes T i n ∧
    ¬ ∃ z, Common T i z ∧ Hit T i m z ∧ Hit T i n z

def HasPair (T i : Nat) := ∃ m n, Pair T i m n
def HasOne (T i : Nat) := ∃ m, Removes T i m

variable {i m n T : Nat} {b : Strip} (c : Entry T)
include c

theorem one_iff (mem : b ∈ strips) (h : b.Has i) : HasOne T i ↔ b.erasers ≠ [] := by
  constructor
  · rintro ⟨m,t⟩ e
    have := ((erasers c mem h).mp t).2
    simp [e] at this
  · intro g
    obtain ⟨m,t⟩ := List.exists_mem_of_ne_nil b.erasers g
    have a := legal mem
    simp only [Strip.legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
    have r := a.1.1.1.1.1.2 _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl t))))
    exact ⟨m,(erasers c mem h).mpr ⟨by omega,by rwa [Nat.min_eq_left r.2]⟩⟩

theorem pair_iff (mem : b ∈ strips) (h : b.Has i) : HasPair T i ↔ b.left ≠ [] := by
  have a := legal mem
  simp only [Strip.legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
  constructor
  · rintro ⟨m,n,u,v,_,p,q,none⟩ eq
    have only (j) (s : j=m ∨ j=n) : Waiting (T+i) j := by rcases s with rfl|rfl <;> assumption
    have cover := (on_loss c (chosen:=fun j => j=m ∨ j=n) only mem h).mp
    have fire : b.trigger (fun j => j=m ∨ j=n) := by
      apply cover
      rintro ⟨z,w,f⟩
      exact none ⟨z,w,f m (.inl rfl),f n (.inr rfl)⟩
    rcases fire with ⟨j,r|r,t⟩|⟨⟨j,_,t⟩,_⟩
    · subst j;exact p ((single c mem h).mpr ⟨u.1,t⟩)
    · subst j;exact q ((single c mem h).mpr ⟨v.1,t⟩)
    · simp [eq] at t
  · intro ne
    have right : (strips.all fun r => decide (r.left ≠ [] → r.right ≠ [])) = true := by decide
    obtain ⟨m,t⟩ := List.exists_mem_of_ne_nil b.left ne
    obtain ⟨n,w⟩ := List.exists_mem_of_ne_nil b.right
      (of_decide_eq_true (List.all_eq_true.mp right _ mem) ne)
    have l := a.1.1.1.1.1.2 _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr t))))
    have r := a.1.1.1.1.1.2 _ (List.mem_append.mpr (.inr w))
    have u := (waits c mem h).mpr l.1
    have v := (waits c mem h).mpr r.1
    obtain ⟨d,x⟩ := a.1.1.1.1.2 _ t
    have y := a.1.1.1.2 _ w
    have tm : min m 39 ∈ b.left := (fold_key a.1.2).mp (by rwa [Nat.min_eq_left l.2])
    have tn : min n 39 ∈ b.right := (fold_key a.2).mp (by rwa [Nat.min_eq_left r.2])
    refine ⟨m,n,u,v,fun e => d (e.symm ▸ w),?_,?_,?_⟩
    · rw [erasers c mem h,Nat.min_eq_left l.2];exact fun k => x k.2
    · rw [erasers c mem h,Nat.min_eq_left r.2];exact fun k => y k.2
    rintro ⟨z,k,j,o⟩
    have only (e) (s : e=m ∨ e=n) : Waiting (T+i) e := by rcases s with rfl|rfl <;> assumption
    apply (on_loss c (chosen:=fun e => e=m ∨ e=n) only mem h).mpr
      (.inr ⟨⟨_,.inl rfl,tm⟩,⟨_,.inr rfl,tn⟩⟩)
    exact ⟨z,k,by rintro e (rfl|rfl) <;> assumption⟩

end AtlasFrontier.LastFailure.Loss1662
