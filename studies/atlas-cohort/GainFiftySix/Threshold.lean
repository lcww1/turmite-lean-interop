import GainFiftySix.Sample

/-! A record cutoff is monotone until one also asks the guard to
exclude revisits. No fixed stage guard can accept a prefix containing
both the sample departure and the next record eight moves later. -/
namespace AtlasFrontier.GainFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR GainForty.Records
open GainTwentyFour.Columns (w)
set_option autoImplicit false
attribute [local irreducible] walk

theorem permission {n j : Nat} (le : n ≤ 58720256)
    (h : Cover path 58720256 (-169) ledger) (one : Once) :
    (∀ i, i < n → permitted j (path i) = true) ↔
      Current ledger j n ∧ (n ≤ 58337301 ∨ j ≤ 58337301) := by
  rw [← h.cutoff first le]
  constructor
  · intro allowed
    refine ⟨fun i lt west => admissible j _ west (allowed i lt),?_⟩
    by_cases late : 58337301 < n
    · have test := allowed _ late
      rw [contact h] at test
      simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
      omega
    omega
  rintro ⟨ok,early⟩ i hi
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  by_cases west : (path i).1 ≤ -169
  · obtain ⟨e,mem,time,xy⟩ := ok i hi west
    have := one i (by omega)
    exact Or.inr ⟨by omega,e,mem,by omega,xy⟩
  exact Or.inl (by omega)

theorem constant_cutoff (n : Nat) :
    (∃ j, Current ledger j n ∧ (n ≤ 58337301 ∨ j ≤ 58337301)) ↔ n ≤ 58337309 := by
  constructor
  · rintro ⟨j,cur,early⟩
    by_cases late : 58337309 < n
    · have no : 58337309 ≤ j := cur (58337309,(-171,88)) (by decide +kernel) late
      omega
    omega
  intro le
  refine ⟨58337301,?_,by omega⟩
  intro e mem lt
  have gap : ledger.all (fun a => decide (a.1 < 58337309 → a.1 ≤ 58337301)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp gap _ mem) (by omega)

/-- The 24th tile expansion is due on departure from (34,176). -/
def Needs (p : Continue.Padding) (n : Nat) :=
  GainForty.Needs p n ∧ (53490032 < n → 6 ≤ p.above)

theorem exit (prior : Segment grid0 w initial at53490032 53490032) :
    (∀ i, i < 53490032 → grid0.Inside (path i)) ∧ path 53490032 = (34,176) ∧
    (walk w blank 53490032).heading = .north ∧ ¬ grid0.Inside (path 53490032) := by
  refine ⟨prior.from_blank.2, ?_⟩
  unfold path pos
  rw [prior.from_blank.1]
  decide +kernel

theorem fits {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 58720256) (prior : Segment grid0 w initial at53490032 53490032)
    (seg : Segment grid w initial at58720256 58720256) :
    GainFour.Fits w p.target n ↔ Needs p n := by
  by_cases early : n ≤ 50331648
  · rw [Needs,GainFortyEight.fits original early GainFortyEight.replay]
    exact ⟨fun h => ⟨h,by omega⟩,And.left⟩
  have prev := GainFortyEight.fits original (Nat.le_refl 50331648) GainFortyEight.replay
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro ok
    refine ⟨?_,fun late => ?_⟩
    · have forced := prev.mp (fun i hi => ok i (by omega))
      unfold GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
        GainEight.Needs GainFour.Needs at forced ⊢
      omega
    have h := GainFour.landing (exit prior).2.1 ok late
    simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
    omega
  rintro ⟨needed,north⟩
  unfold GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
    GainEight.Needs GainFour.Needs at needed
  by_cases before : n ≤ 53490032
  · apply GainFour.covers prior before
    simp only [Octa.Repack.contains,grid0,pad,Continue.Padding.source,
      Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
    omega
  apply GainFour.covers seg le
  simp only [Octa.Repack.contains,grid,pad,
    Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
  omega

end AtlasFrontier.GainFiftySix
