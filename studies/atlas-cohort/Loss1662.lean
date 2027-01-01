import Loss1662.Example
import Loss1662.Mixed

/-! LRLRLRRLRRRLLRL, lag 260. The entrance, the boundary of the
exterior and 139 phase readings are explicit hypotheses.

* `absolute` locates all losses at arbitrary physical starts.
* `individual` and `breakdown` count the individual offsets.
* `classify` works for any subfamily of initial waits. Every
  erasing family contains a sufficient singleton or pair (`extract`).
* `sharp` and `saturated` identify the optimal uniform singleton
  cutoff and its physical meaning.
-/
namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (Waiting)
set_option autoImplicit false

/-- Physical clock, with no lower bound on S. -/
theorem physical {T S : Nat} (c : Entry T) {chosen : Nat → Prop}
    (only : ∀ m, chosen m → Waiting S m) :
    (Overlap S ∧ (∃ z, GapBlank.Shared TwoWait.band.word S 260 TwoWait.axis.d z) ∧
      ¬∃ z, GapBlank.Shared TwoWait.band.word S 260 TwoWait.axis.d z ∧
        ∀ m, chosen m → GapBlank.Witness TwoWait.band.word S 260 TwoWait.axis.d m z) ↔
      ∃ b ∈ strips, (T+b.lo ≤ S ∧ S < T+b.stop) ∧ b.trigger chosen := by
  by_cases h : T ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [overlap c]
    change Erased T i chosen ↔ _
    simp only [classify c only,Strip.Has,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left]
  refine iff_of_false ?_ ?_
  · rintro ⟨⟨m,_,p,_,_,bad,_⟩,_⟩
    exact h ((interrupted_at c.toArrivalWithMarks _ _ p).mp bad).1
  · rintro ⟨_,_,⟨a,_⟩,_⟩;omega

theorem proposed (c : Entry 86636585) (S : Nat) :
    Disappearance S ↔ ∃ b ∈ strips, 86636585+b.lo ≤ S ∧ S < 86636585+b.stop :=
  absolute c

theorem delegates {T i : Nat} (c : Entry T) (h : TwoWait.Window i) (chosen : Nat → Prop)
    (only : ∀ m, chosen m → Waiting (T+i) m) :
    (¬ ∃ z, TwoWait.Survives T i chosen z) ↔ chosen 22 ∧ chosen 23 :=
  TwoWait.removal (old c) h chosen only

end AtlasFrontier.LastFailure.Loss1662
