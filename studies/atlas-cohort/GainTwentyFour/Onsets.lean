import GainTwentyFour.Coincidence

/-! The 729 seeds have common onset times for the same displacement and lag. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop
open LastFailure.LLRRLLR GainSixteen
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option Elab.async false
attribute [local irreducible] walk

variable {s : State}

private theorem compare_at (c : Candidate s) (i : Nat) :
    pos w s (12+i) = pos w (Seeds.initialState true) (2+i) ∧
    dir w s (12+i) = dir w (Seeds.initialState true) (2+i) ∧
    old w s (12+i) = old w (Seeds.initialState true) (2+i) :=
  ⟨congrArg Probe.Pose.cell (c.reference i).1,
   congrArg Probe.Pose.face (c.reference i).1,(c.reference i).2⟩

private theorem penultimate (c : Candidate s) :
    pos w s 10 = pos w (Seeds.initialState true) 0 :=
  by
    have cell : (Probe.finish top (descent.take 10)).cell = pos w (Seeds.initialState true) 0 := by decide +kernel
    change (Probe.pose (walk w s 10)).cell = _
    rw [c.first 10 (by decide),cell]

private theorem last (c : Candidate s) :
    Probe.pose (walk w s 11) = Probe.pose (walk w (Seeds.initialState true) 1) :=
  by
    rw [c.first 11 (by decide)]
    decide +kernel

def Paired (s : State) (j : Nat) :=
  pos w s (j+204) = shift band.drift (pos w s j) ∧ dir w s (j+204) = dir w s j

private theorem paired (c : Candidate s) (j : Nat) (le : 12 ≤ j) : Paired s j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨x,d,_⟩ := compare_at c i
  obtain ⟨y,e,_⟩ := compare_at c (i+204)
  unfold Paired
  rw [Nat.add_assoc,x,d,y,e,← Nat.add_assoc]
  exact Seeds.from_two true _ (by omega)

/-- The last positional, heading and old-phase failures are at 10, 11 and 61. -/
theorem Candidate.onsets (c : Candidate s) (t : Nat) :
    (Translates w s t 204 band.drift ↔ 11 ≤ t) ∧
    ((∀ j, t ≤ j → Paired s j) ↔ 12 ≤ t) ∧
    (Repeats w s t 204 band.drift ↔ 62 ≤ t) := by
  obtain ⟨x10,x11,d11⟩ := Seeds.comparisons true
  have y11 : pos w s 11 = pos w (Seeds.initialState true) 1 :=
    congrArg Probe.Pose.cell (last c)
  have e11 : dir w s 11 = dir w (Seeds.initialState true) 1 :=
    congrArg Probe.Pose.face (last c)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro tr
    apply Nat.lt_of_not_le
    intro small
    have h := tr 10 small
    rw [penultimate c,show 10+204=12+202 by decide,(compare_at c 202).1] at h
    exact Bool.noConfusion (x10.mp h)
  · intro le j hj
    by_cases eq : j = 11
    · rw [eq,y11,show 11+204=12+203 by decide,(compare_at c 203).1]
      exact x11
    exact (paired c j (by omega)).1
  · intro tr
    apply Nat.lt_of_not_le
    intro small
    have h := (tr 11 small).2
    rw [e11,show 11+204=12+203 by decide,(compare_at c 203).2.1] at h
    exact Bool.noConfusion (d11.mp h)
  · intro le j hj
    exact paired c j (by omega)
  · intro tr
    apply Nat.lt_of_not_le
    intro small
    have h := (tr 61 small).2.2
    rw [show 61+204=12+253 by decide,(compare_at c 253).2.2,
        show 61=12+49 by decide,(compare_at c 49).2.2] at h
    exact Seeds.mismatch true h
  · intro le j hj
    obtain ⟨x,d⟩ := paired c j (by omega)
    refine ⟨x,d,?_⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 12 ≤ j)
    rw [Nat.add_assoc,(compare_at c (i+204)).2.2,(compare_at c i).2.2,← Nat.add_assoc]
    exact (Seeds.periodic true (2+i) (by omega)).2.2

theorem onsets (n : Fin 729) (t : Nat) :
    (Translates w (family n) t 204 band.drift ↔ 11 ≤ t) ∧
    ((∀ j, t ≤ j → Paired (family n) j) ↔ 12 ≤ t) ∧
    (Repeats w (family n) t 204 band.drift ↔ 62 ≤ t) :=
  (candidate n).onsets t

end AtlasFrontier.GainTwentyFour.Columns
