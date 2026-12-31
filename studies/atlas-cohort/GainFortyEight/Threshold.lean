import GainFortyEight.Eligibility
import GainForty.Growth
import GainForty.Complete

/-! A time cutoff j in the record log allows a prefix of n moves
exactly when no record time lies strictly between j and n. -/
namespace AtlasFrontier.GainForty.Records
open TurmiteInterop
set_option autoImplicit false

def Current (xs : Log) (j n : Nat) := ∀ e ∈ xs, e.1 < n → e.1 ≤ j

theorem Cover.cutoff {p : Nat → Cell} {limit n j : Nat} {cut : Int} {xs : Log}
    (h : Cover p limit cut xs) (first : Irredundant limit cut xs) (le : n ≤ limit) :
    (∀ i, i < n → (p i).1 ≤ cut → Reported xs (j+1) (p i)) ↔ Current xs j n := by
  constructor
  · intro allowed e mem lt
    obtain ⟨_,west,fresh⟩ := first e mem
    have here := h.occurs e mem
    have ok := allowed e.1 lt (here.symm ▸ west)
    rw [here] at ok
    obtain ⟨a,ha,early,xy⟩ := ok
    exact Nat.le_of_not_lt fun later => fresh ⟨a,ha,by omega,xy⟩
  intro ok i hi west
  obtain ⟨e,mem,early,xy⟩ := h.covers i (by omega) west
  have := ok e mem (by omega)
  exact ⟨e,mem,by omega,xy⟩

end AtlasFrontier.GainForty.Records

namespace AtlasFrontier.GainFortyEight
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR GainForty.Records
open GainTwentyFour.Columns (w)
set_option autoImplicit false
attribute [local irreducible] walk

theorem permission {n j : Nat} (le : n ≤ 50331648)
    (h : Cover (pos w blank) 50331648 (-169) ledger) :
    (∀ i, i < n → permitted j (pos w blank i) = true) ↔ Current ledger j n := by
  rw [← h.cutoff first le]
  constructor
  · exact fun allowed i lt west => admissible j _ west (allowed i lt)
  intro ok i hi
  simp only [permitted,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq]
  by_cases west : (pos w blank i).1 ≤ -169
  · obtain ⟨e,mem,time,xy⟩ := ok i hi west
    exact Or.inr ⟨e,mem,by omega,xy⟩
  exact Or.inl (by omega)

theorem current_final (j : Nat) : Current ledger j 50331648 ↔ 43190867 ≤ j := by
  constructor
  · intro ok
    exact ok (43190867,(-178,43)) (by decide +kernel) (by decide)
  intro late e mem _
  have bound : ledger.all (fun e => decide (e.1 ≤ 43190867)) = true := by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.mp bound e mem)
  omega

/-- No new tile expansion is required. -/
theorem fits {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 50331648) (seg : Segment grid w initial at50331648 50331648) :
    GainFour.Fits w p.target n ↔ GainForty.Needs p n := by
  by_cases early : n ≤ 42074112
  · exact GainForty.growth original early
  constructor
  · intro ok
    have prev := (GainForty.growth original (Nat.le_refl 42074112)).mp
      (fun i hi => ok i (by omega))
    unfold GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
      GainEight.Needs GainFour.Needs at prev ⊢
    omega
  intro needed
  apply GainFour.covers seg le
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  unfold GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
    GainEight.Needs GainFour.Needs at needed
  simp only [Octa.Repack.contains,grid,GainForty.LLRRLLR.grid,GainForty.LLRRLLR.pad1,
    Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
  omega

end AtlasFrontier.GainFortyEight
