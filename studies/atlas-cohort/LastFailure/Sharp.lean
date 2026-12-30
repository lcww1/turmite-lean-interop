import LastFailure.Blank
import LastFailure.Complexity
/-! LLRL attains the lag-independent bound on the number of runs. -/

namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def atPhase (i : Nat) : Panel :=
  match plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop)) with
  | none => broad
  | some g => g.box

theorem sharp :
    ∃ f : Nat → Panel, (∀ i, i < 384 → Hull band.word (256241+i) 384 (f i)) ∧
      1 + changes f 383 = 1 + 2*(4+4) := by
  have ok : (plan.all fun g => g.check broad 384 (path ++ path.map (shift (4,4) 1))) = true :=
    by decide +kernel
  have existsBox : ((List.range 384).all fun i =>
      (plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true := by decide +kernel
  refine ⟨atPhase,?_,by decide +kernel⟩
  intro i hi
  have h := List.all_eq_true.mp existsBox i (List.mem_range.mpr hi)
  obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp h
  have m := List.mem_of_find?_eq_some e
  have valid := List.find?_some e
  obtain ⟨lo,up⟩ := of_decide_eq_true valid
  unfold atPhase
  rw [e]
  exact ((Profile.sound (walk.twice translation) (List.all_eq_true.mp ok g m)).2.2 i lo up).1

end AtlasFrontier.LastFailure.LLRL
