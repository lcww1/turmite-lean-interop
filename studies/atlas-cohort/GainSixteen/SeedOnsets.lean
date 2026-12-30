import GainSixteen.SeedTail

/-! The two entries agree on all future observations, but their
positional and heading onsets differ at the least positional lag. -/
namespace AtlasFrontier.GainSixteen.Seeds
open TurmiteInterop TurmiteInterop.SparseReplay
open LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def Pose (r : Bool) (j : Nat) :=
  let s := initialState r
  pos (ant band) s (j+204) = shift band.drift (pos (ant band) s j) ∧
    dir (ant band) s (j+204) = dir (ant band) s j

variable {r : Bool}

private theorem within {n k : Nat} {a c : Snapshot}
    (left : walk (ant band) (initialState r) k = decode box a)
    (right : walk (ant band) (initialState r) (k+204) = decode box c)
    (test : GainOnly.paired band box n a c = true) :
    ∀ j, k ≤ j → j < k+n → Pose r j := by
  induction n generalizing k a c with
  | zero => intro j; omega
  | succ n ih =>
    rw [GainOnly.paired,Bool.and_eq_true,decide_eq_true_eq] at test
    intro j lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · dsimp only [Pose,pos,dir]
      rw [left,right]
      refine ⟨?_,test.1.2⟩
      simpa [SparseReplay.decode,shift,TurmiteLean.Highways.Frontier.shift] using test.1.1
    cases ha : advance box (ant band) a with
    | none => simp [ha] at test
    | some x =>
      cases hc : advance box (ant band) c with
      | none => simp [ha,hc] at test
      | some y =>
        have u : walk (ant band) (initialState r) (k+1) = decode box x := by
          rw [walk,left]; exact (advance_sound box ha).2
        have v : walk (ant band) (initialState r) (k+1+204) = decode box y := by
          rw [Nat.add_right_comm k 1,walk,right]; exact (advance_sound box hc).2
        exact ih u v (by simpa [ha,hc] using test.2) j (by omega) (by omega)

theorem from_two (r : Bool) (j : Nat) (lo : 2 ≤ j) : Pose r j := by
  by_cases early : j < 52
  · exact within (k := 2) (n := 50)
      (checkpoint 2 (by cases r <;> decide +kernel))
      (checkpoint 206 (by cases r <;> decide +kernel))
      (by cases r <;> decide +kernel) j lo early
  have h := periodic r j (by omega)
  exact ⟨h.1,h.2.1⟩

theorem mismatch (r : Bool) :
    old (ant band) (initialState r) (51+204) ≠ old (ant band) (initialState r) 51 := by
  unfold old
  rw [checkpoint (r := r) 255 (by cases r <;> decide +kernel),
      checkpoint (r := r) 51 (by cases r <;> decide +kernel)]
  cases r <;> decide +kernel

theorem first_heading :
    dir (ant band) (initialState false) (0+204) = dir (ant band) (initialState false) 0 := by
  unfold dir
  rw [checkpoint (r := false) 204 (by decide +kernel)]
  decide +kernel

/-- In the phase-1 branch position and heading start together at 0.
In the phase-4 branch they begin at 1 and 2, respectively. Both first
repeat their complete observations at 52. -/
theorem onsets (r : Bool) (n : Nat) :
    (Translates (ant band) (initialState r) n 204 band.drift ↔ (if r then 1 else 0) ≤ n) ∧
    ((∀ j, n ≤ j → Pose r j) ↔ (if r then 2 else 0) ≤ n) ∧
    (Repeats (ant band) (initialState r) n 204 band.drift ↔ 52 ≤ n) := by
  obtain ⟨first,second,direction⟩ := comparisons r
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro tr
    by_cases zero : n = 0
    · rw [first.mp (tr 0 (by omega))]
      exact Nat.zero_le _
    split <;> omega
  · intro h j hj
    by_cases zero : j = 0
    · subst j
      exact first.mpr (by cases r <;> simp at h ⊢ <;> omega)
    by_cases one : j = 1
    · subst j; exact second
    exact (from_two r j (by omega)).1
  · intro tr
    by_cases early : n ≤ 1
    · rw [direction.mp (tr 1 early).2]
      exact Nat.zero_le _
    split <;> omega
  · intro h j hj
    by_cases early : j < 2
    · have eq : r = false := by cases r <;> simp at h ⊢ <;> omega
      subst r
      rcases Nat.eq_or_lt_of_le (Nat.zero_le j) with rfl | lt
      · exact ⟨first.mpr rfl,first_heading⟩
      rw [show j = 1 by omega]
      exact ⟨second,direction.mpr rfl⟩
    exact from_two r j (by omega)
  · intro tr
    apply Nat.lt_of_not_le
    intro small
    exact mismatch r (tr 51 small).2.2
  · intro h j hj
    exact periodic r j (by omega)

end AtlasFrontier.GainSixteen.Seeds
