import Gap328.Terminal
import LastFailure.Gaps

/-! The base-lag schedule has two distinct successful intervals.
An arbitrary lag cannot introduce additional start times. -/
namespace AtlasFrontier.Gap328
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle Short62 TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- Reduce existence at any lag to the least lag without assuming that the
successful starts form a final interval. -/
theorem at_least_lag {b : Zone} {N T p m : Nat} {flex : Bool}
    (proof : Classified b TurmiteInterop.blank T p m flex)
    (hp : 0 < p) (hd : b.drift ≠ (0,0)) (clock : Boundary b p N T)
    (tr : Translation.Events b.word b.drift p T) (S : Nat) :
    (∃ q v, Good b.word S q v) ↔ Good b.word S p b.drift := by
  constructor
  · rintro ⟨q,v,W,r⟩
    have lo := (any_event_iff hp (clock.onsets tr).2.2 S).mp ⟨q,v,r.positive,r.readings⟩
    obtain ⟨k,hk,rfl,rfl⟩ := proof.allowed r.positive
      (T := S) (v := v) (fun t ht => congrArg Reading.cell (r.readings t ht))
    obtain ⟨U,u⟩ := hull_exists b.word S hp
    have now : Translation.Events b.word b.drift p S := fun t ht => tr t (by omega)
    exact ⟨_,r.reduce_lag now hp hd hk u⟩
  exact fun h => ⟨_,_,h⟩

theorem positive : 0 < 328 := by decide
theorem moves : band.drift ≠ (0,0) := by decide
theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel
theorem alternative : LeastAlternative claim := alt_sound (by decide +kernel)

theorem classified : Classified band TurmiteInterop.blank 508401 328 claim.visits true :=
  classify observations positive moves walk (by decide +kernel)
    (Grouped.sound (key := key) (by decide +kernel))
    ((rotationTest_iff (ant band) claim.visits).mpr
      ⟨claim.alt,alternative.1,alternative.2.1,alternative.2.2.1⟩)

theorem any_rectangle (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ Good band.word S 328 band.drift :=
  at_least_lag classified positive moves boundary observations S

theorem fits : (plan.all fun g =>
    g.check broad 328 (path ++ path.map (shift band.drift 1))) = true := by decide +kernel

/-- The number of full copies that must be skipped, indexed by phase. -/
def rows : List Row := [⟨0,44,1⟩,⟨44,316,2⟩,⟨316,322,1⟩,⟨322,328,0⟩]

theorem table : Correct band.word 508401 328 band.drift rows :=
  (LastFailure.sound observations positive moves conflicts walk plan fits (by decide +kernel)).regroup
    (by decide +kernel)

theorem passing (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ 508723 ≤ S ∧ (S < 508773 ∨ 509045 ≤ S) := by
  by_cases lo : 508401 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [any_rectangle,table.query]
    simp [accepts,rows]
    omega
  constructor
  · rintro ⟨q,v,W,r⟩
    exact (lo ((any_event_iff positive (boundary.onsets observations).2.2 S).mp
      ⟨q,v,r.positive,r.readings⟩)).elim
  · omega

theorem runs : boxes claim := by
  have find : ((List.range 328).all fun i =>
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

end AtlasFrontier.Gap328
