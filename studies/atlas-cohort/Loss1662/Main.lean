import Loss1662.Totals

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Common Waiting)
open TurmiteInterop (Interrupted)

def Overlap (S : Nat) :=
  ∃ m n, 0 < m ∧ 0 < n ∧ m ≠ n ∧
    Interrupted (TwoWait.test m) S ∧ Interrupted (TwoWait.test n) S

def Disappearance (S : Nat) :=
  Overlap S ∧ (∃ z, GapBlank.Shared band.word S 260 axis.d z) ∧
    ¬∃ z, GapBlank.Explains band.word S 260 axis.d z

variable {T i S : Nat} (c : Entry T)
include c

theorem overlap : Overlap (T+i) ↔ 2 ≤ (live i).length := by
  have pair : (∃ m ∈ live i, ∃ n ∈ live i, m ≠ n) ↔ 2 ≤ (live i).length := by
    have nd := distinct i
    cases e : live i with
    | nil => simp
    | cons m xs =>
      cases xs with
      | nil => simp
      | cons n ys =>
        rw [e] at nd
        constructor
        · intro; simp
        · intro
          exact ⟨m,List.mem_cons_self,n,List.mem_cons_of_mem _ List.mem_cons_self,
            fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩
  rw [← pair]
  simp only [interrupt c.toArrivalWithMarks,Overlap]
  constructor
  · rintro ⟨m,n,p,q,d,a,b⟩;exact ⟨m,⟨p,a⟩,n,⟨q,b⟩,d⟩
  · rintro ⟨m,⟨p,a⟩,n,⟨q,b⟩,d⟩;exact ⟨m,n,p,q,d,a,b⟩

theorem absolute :
    Disappearance S ↔ ∃ b ∈ strips, T+b.lo ≤ S ∧ S < T+b.stop := by
  by_cases h : T ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Disappearance,overlap c]
    change Loss T i ↔ _
    simp only [exactly c,Strip.Has,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left]
  refine iff_of_false ?_ ?_
  · rintro ⟨⟨m,_,p,_,_,bad,_⟩,_⟩
    exact h ((interrupted_at c.toArrivalWithMarks _ _ p).mp bad).1
  · rintro ⟨_,_,a,_⟩;omega

theorem first_wait (h : Loss T i) (m : Nat) : Waiting (T+i) m ↔ 15 ≤ m := by
  obtain ⟨_,mem,a⟩ := (exactly c).mp h
  exact waits c mem a

theorem breakdown :
    num (fun i => Loss T i ∧ Removes T i 15) = 672 ∧
    num (fun i => Loss T i ∧ ¬Removes T i 15 ∧ ∃ j, Removes T i j) = 630 ∧
    num (fun i => Loss T i ∧ ∀ j, ¬Removes T i j) = 360 := by
  have a := by_least c 15
  have d := by_least c 0
  have first : (fun i => Loss T i ∧ Removes T i 15) = (fun i => Loss T i ∧ Least T i 15) := by
    funext j;apply propext
    apply and_congr_right
    intro h
    exact ⟨fun e => ⟨e,fun m u => (first_wait c h m).mp u.1⟩,fun e => e.1⟩
  rw [first]
  refine ⟨a.trans (by decide +kernel),?_,d.trans (by decide +kernel)⟩
  have eq : (fun i => Loss T i ∧ ¬ Removes T i 15 ∧ ∃ j, Removes T i j) =
      (fun i => Loss T i ∧ ¬ Least T i 15 ∧ ¬Least T i 0) := by
    funext j;apply propext
    apply and_congr_right
    intro h
    have e : Removes T j 15 ↔ Least T j 15 :=
      ⟨fun t => ⟨t,fun m u => (first_wait c h m).mp u.1⟩,fun t => t.1⟩
    rw [e]
    change (_ ∧ _) ↔ (_ ∧ ¬∀ m, ¬Removes T j m)
    simp
  rw [eq]
  unfold num
  refine (census (fun s => s.loss && decide (s.least ≠ 15 ∧ s.least ≠ 0)) _ ?_).trans
    (by decide +kernel)
  intro s mem j h
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,← where_loss c mem h]
  exact and_congr_right fun u => and_congr (not_congr (minimum c mem h u))
    (not_congr (minimum c mem h u))

end AtlasFrontier.LastFailure.Loss1662
