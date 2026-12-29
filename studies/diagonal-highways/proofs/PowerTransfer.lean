module

public import PowerTransfer.Coding
@[expose] public section

/-! Two consequences stated using the public types of TurmiteLean Interop. -/
set_option autoImplicit false
namespace PowerTransfer
open Eighteen
open TurmiteLean.Highways.Memory

/-- A direct counterexample in the published API. There are no assumptions.
It exhibits a valid, infinitely painted six-phase start with a positional
highway but no finite-control highway. -/
theorem fails_without_finite_paint :
    ∃ (w : TurmiteInterop.Word) (s : TurmiteInterop.State),
      w.turns.length = 6 ∧ TurmiteInterop.Valid w s ∧ ¬ TurmiteInterop.Painted s ∧
      TurmiteInterop.Highway w s ∧
      ¬ TurmiteInterop.Steady.Highway (TurmiteInterop.machine w 5) (TurmiteInterop.encode s 5) := by
  let w := rule 2 (by decide)
  let s := diagonal isSquare
  obtain ⟨ok,unbounded,_,_,hw,no⟩ := finite_paint_essential 2 (by decide)
  refine ⟨word w,state s,rfl,valid ok,unbounded,?_,no⟩
  unfold TurmiteInterop.Highway TurmiteInterop.Translates
  rw [position]
  exact hw

/-- At just six phases and with a single initial mark, every proposed
common onset bound fails. Nevertheless the least observed lag is always 18. -/
theorem no_uniform_onset (B : Nat) :
    let w := rule 2 (by decide)
    ∃ s, Valid w s ∧ Painted s ∧
      Translates w s 38 18 (-1,-1) ∧
      TurmiteInterop.LeastLag (lags w s) 18 ∧ ¬ traceFrom w s B 18 (-1,-1) := by
  obtain ⟨_,path,leastLag,onset⟩ := single_mark 2 (by decide) B
  refine ⟨marked B, marked_valid (by decide) B, marked_painted B,
    (path 38).mpr (by decide),leastLag,?_⟩
  rw [onset]
  omega

end PowerTransfer
