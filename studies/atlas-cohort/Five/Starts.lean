import Five.Count

/-! Passing, waiting and interrupted tests at the peak. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Interruptions

theorem all_multiples (S : Nat) :
    (∀ m, 0 < m → Good band.word S (610*m) (drift m)) ↔ 912785 ≤ S := by
  constructor
  · intro h
    exact ((fixed S 19 (by decide)).mp (h _ (by decide))).1
  intro lo m hm
  have h := interval_bounds hm
  rw [fixed _ _ hm]
  have limit : initialWait m ≤ 7420 := by
    simp only [TurmiteInterop.Interruptions.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  refine ⟨by omega,?_⟩
  cases e : contains (pauses m) (S-905365) with
  | false => rfl
  | true => have := bounds h e;omega

theorem first (m : Nat) (hm : 0 < m) :
    Good band.word (905365+initialWait m) (610*m) (drift m) ∧
    ∀ S, Good band.word S (610*m) (drift m) → 905365+initialWait m ≤ S := by
  refine ⟨(multiples _ m hm).mpr ⟨Nat.le_refl _,?_⟩,fun S g => ((fixed S m hm).mp g).1⟩
  cases e : contains (pauses m) (initialWait m) with
  | false => rfl
  | true => have := bounds (interval_bounds hm) e;omega

theorem first_bounds {m : Nat} (hm : 0 < m) :
    (m < 8 → initialWait m ≤ 732) ∧ (8 ≤ m → 3172 ≤ initialWait m) := by
  have h : ((List.range 19).all fun j =>
      decide ((j+1 < 8 → firstPass (j+1) ≤ 732) ∧
        (8 ≤ j+1 → 3172 ≤ firstPass (j+1)))) = true := by decide
  have k : key m - 1 < 19 := by unfold key; omega
  have e := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr k))
  rw [show key m - 1 + 1 = key m by unfold key; omega] at e
  change (_ → initialWait m ≤ 732) ∧ (_ → 3172 ≤ initialWait m) at e
  have := show (key m < 8 ↔ m < 8) ∧ (8 ≤ key m ↔ 8 ≤ m) by unfold key;omega
  omega

theorem at_peak {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048) (hm : 0 < m) :
    (Good band.word (905365+i) (610*m) (drift m) ↔ m ≤ 2) ∧
    (TurmiteInterop.Interrupted (fun t => Good band.word t (610*m) (drift m))
      (905365+i) ↔ 3 ≤ m ∧ m ≤ 7) ∧
    ((∀ t, t ≤ 905365+i → ¬ Good band.word t (610*m) (drift m)) ↔ 8 ≤ m) := by
  have e := (listed i m).symm
  rw [(maximum i).2.2 lo hi] at e
  simp [hm] at e
  obtain ⟨small,big⟩ := first_bounds hm
  rw [multiples i m hm, interrupted_at _ m hm,Nat.add_sub_cancel_left]
  refine ⟨?_,?_,?_⟩
  · simp [← Bool.not_eq_true,e]; omega
  · rw [e];omega
  · constructor
    · intro wait
      apply Classical.byContradiction
      intro bad
      have := small (by omega)
      exact wait _ (by omega) (first m hm).1
    intro later t l h
    have := (first m hm).2 t h
    have := big later
    omega

end AtlasFrontier.Five
