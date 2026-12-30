import Gap726.Intervals
import Short16.Entry

/-! The first successful starts for this path do not form a final interval.
The aggregate records the first success, even when later starts can fail. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

theorem passing (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ 101327 ≤ S ∧ (S < 101501 ∨ 102013 ≤ S) := by
  rw [any_rectangle]
  change Pass 1 S ↔ _
  rw [exact_schedule 1 _ (by decide)]
  simp [waitFor]

private theorem runs : boxes claim := by
  have fits : (plan.all fun g =>
      g.check broad 726 (path ++ path.map (shift band.drift 1))) = true := by decide +kernel
  have find : ((List.range 726).all fun i =>
      (plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true := by decide +kernel
  refine ⟨panelAt broad plan,?_,by decide +kernel⟩
  intro i hi
  obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp find i (List.mem_range.mpr hi))
  have m := List.mem_of_find?_eq_some e
  have valid := List.find?_some e
  obtain ⟨lo,up⟩ := of_decide_eq_true valid
  unfold panelAt
  rw [e]
  exact ((Profile.sound (walk.twice observations) (List.all_eq_true.mp fits g m)).2.2 i lo up).1

def result : Entry := by
  refine ⟨claim,at101299.cell,.south,plan[0].box,positive,moves,primitive,alternative,
    classified,boundary,observations,?_,?_,runs,(Comparison.state_at seg101299).1,?_,?_⟩
  · exact first 1 (by decide)
  · exact fun S h => ((passing S).mp h).1
  · have h : PowerTransfer.side (orbit band.word 101300).heading = .south :=
      (Comparison.state_at seg101300).2.1
    change (orbit band.word 101300).heading = .south
    cases e : (orbit band.word 101300).heading <;> rw [e] at h <;> first | rfl | contradiction
  · exact ((Profile.sound (g := plan[0]) (B := broad) (walk.twice observations)
      (by decide +kernel)).2.2 0 (by decide) (by decide)).1

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
