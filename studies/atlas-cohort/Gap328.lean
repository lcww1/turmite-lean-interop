import Gap328.Corner
import Gap328.Clear

/-! Exactly fifty successful starting clocks, a gap of 272, then permanence.
The census entry records the first success. -/
namespace AtlasFrontier.Gap328
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle Short16
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def available (S : Nat) := ∃ q v, Good band.word S q v

/-- The initial successful run meets both sides of a period boundary. -/
theorem fifty :
    ¬ available 508722 ∧
    (∀ j, j < 50 → available (508723+j)) ∧
    (∀ j, j < 272 → ¬ available (508773+j)) ∧
    (∀ S, 509045 ≤ S → available S) := by
  simp only [available,passing]
  refine ⟨by decide,fun j hj => ?_,fun j hj => ?_,fun t ht => ?_⟩ <;> omega

theorem unique_gap (S : Nat) : Gap available 508401 S ↔ S = 508773 := by
  simp only [Gap,available,passing]
  constructor
  · rintro ⟨⟨n,eq,prev⟩,failed,_⟩
    omega
  · rintro rfl
    exact ⟨⟨371,by decide,by decide⟩,by decide,509045,by decide,by decide⟩

/-- At larger multiples no transient success precedes the permanent tail. -/
theorem multiplier_gap (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 508401 S ↔ m = 1 ∧ S = 508773 := by
  simp only [Gap,exact_schedule _ _ hm]
  constructor
  · rintro ⟨⟨n,eq,prev⟩,failed,_⟩
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨371,by decide,by decide⟩,by decide,509045,by decide,by decide⟩

theorem permanent (S : Nat) : (∀ t, S ≤ t → available t) ↔ 509045 ≤ S := by
  constructor
  · intro good
    apply Nat.le_of_not_lt
    intro h
    have := (passing _).mp (good 509044 (by omega))
    omega
  · intro lo t ht
    exact (passing _).mpr (by omega)

def result : Entry := by
  refine ⟨claim,at508400.cell,.east,plan[0].box,positive,moves,primitive,alternative,
    classified,boundary,observations,?_,?_,runs,(Comparison.state_at seg508400).1,?_,?_⟩
  · exact (any_rectangle _).mp ((passing 508723).mpr (by decide))
  · exact fun S h => ((passing S).mp h).1
  · have h : PowerTransfer.side (orbit band.word 508401).heading = .east :=
      (Comparison.state_at seg508401).2.1
    change (orbit band.word 508401).heading = .east
    cases e : (orbit band.word 508401).heading <;> rw [e] at h <;> first | rfl | contradiction
  · exact ((Profile.sound (g := plan[0]) (B := broad) (walk.twice observations)
      (by decide +kernel)).2.2 0 (by decide) (by decide)).1

end AtlasFrontier.Gap328
