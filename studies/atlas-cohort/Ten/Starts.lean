import Ten.Schedule

/-! Passing, waiting and interrupted tests at the peak. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Interruptions

theorem all_multiples (S : Nat) :
    (∀ m, 0 < m → Good band.word S (172*m) (drift m)) ↔ 9623261 ≤ S := by
  constructor
  · intro h
    exact ((fixed S 25 (by decide)).mp (h _ (by decide))).1
  intro lo m hm
  have h := interval_bounds hm
  rw [fixed _ _ hm]
  have limit : initialWait m ≤ 3096 := by
    simp only [TurmiteInterop.Interruptions.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  refine ⟨by omega,?_⟩
  cases e : contains (pauses m) (S-9620165) with
  | false => rfl
  | true => have := bounds h e;omega

theorem first (m : Nat) (hm : 0 < m) :
    Good band.word (9620165+initialWait m) (172*m) (drift m) ∧
    ∀ S, Good band.word S (172*m) (drift m) → 9620165+initialWait m ≤ S := by
  refine ⟨(multiples _ m hm).mpr ⟨Nat.le_refl _,?_⟩,fun S g => ((fixed S m hm).mp g).1⟩
  cases e : contains (pauses m) (initialWait m) with
  | false => rfl
  | true => have := bounds (interval_bounds hm) e;omega

theorem first_bounds {m : Nat} (hm : 0 < m) :
    (m < 15 → initialWait m ≤ 1204) ∧ (15 ≤ m → 2754 ≤ initialWait m) := by
  have h : ((List.range 25).all fun j =>
      decide ((j+1 < 15 → firstPass (j+1) ≤ 1204) ∧
        (15 ≤ j+1 → 2754 ≤ firstPass (j+1)))) = true := by decide
  have k : key m - 1 < 25 := by unfold key; omega
  have e := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr k))
  rw [show key m - 1 + 1 = key m by unfold key; omega] at e
  change (_ → initialWait m ≤ 1204) ∧ (_ → 2754 ≤ initialWait m) at e
  have := show (key m < 15 ↔ m < 15) ∧ (15 ≤ key m ↔ 15 ≤ m) by unfold key;omega
  omega

theorem at_peak {i m : Nat} (lo : 2674 ≤ i) (hi : i < 2752) (hm : 0 < m) :
    (Good band.word (9620165+i) (172*m) (drift m) ↔ m ≤ 4) ∧
    (TurmiteInterop.Interrupted (fun t => Good band.word t (172*m) (drift m))
      (9620165+i) ↔ 5 ≤ m ∧ m ≤ 14) ∧
    ((∀ t, t ≤ 9620165+i → ¬ Good band.word t (172*m) (drift m)) ↔ 15 ≤ m) := by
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

end AtlasFrontier.Ten
