module

public import Thirteen.Geometry
public import Thirteen.Exit

@[expose] public section


/-! The four earliest times on the blank walk. Positive lag, drift and
panel can be chosen separately in each existential. See THIRTEEN-ALL.md. -/
namespace AtlasFrontier.Verified.LLLLLLRRRRLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

theorem unflagged :
    ¬ band.flag (1,-2) ∧ ¬ band.flag (2,-2) ∧ ¬ band.flag (1,-1) := by decide +kernel

theorem four_onsets (T : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q T) ↔ 210 ≤ T) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q T) ↔ 211 ≤ T) ∧
    ((∃ q, 0 < q ∧ ∀ t, T ≤ t → turnAt (t+q) = turnAt t) ↔ 211 ≤ T) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q T) ↔ 233 ≤ T) ∧
    ((∃ q v W, Rectangle band.word T q v W) ↔ 291 ≤ T) := by
  refine ⟨any_position_iff (by decide) positions_iff T,
    any_pose_iff (by decide) poses_iff T,
    any_turn_iff (by decide) turns_iff T,
    any_event_iff (by decide) events_iff T,?_,?_⟩
  · rintro ⟨q,v,W,r⟩
    exact any_rectangle r
  · intro h
    exact ⟨180,(2,2),(rectangle_lags T 180 (2,2)).mpr ⟨h,0,rfl,rfl⟩⟩

/-- Endpoints suffice for minimality, even with independent lags and drifts. -/
theorem smallest (a b : Nat) :
    (∀ t, a ≤ t → t ≤ b → Rectangle band.word (291+t) 180 (2,2) (hull a b 0)) ∧
    ∀ {W : Panel} {p q : Nat} {u v : Cell},
      Rectangle band.word (291+a) p u W → Rectangle band.word (291+b) q v W →
      (∀ z, (hull a b 0).Inside z → W.Inside z) ∧
      (hull a b 0).width ≤ W.width ∧ (hull a b 0).height ≤ W.height ∧
      (hull a b 0).width*(hull a b 0).height ≤ W.width*W.height := by
  have e := exact_interval a b 0
  refine ⟨e.1,?_⟩
  intro W p q u v first last
  obtain ⟨_,i,rfl,_⟩ := (rectangle_lags _ _ _).mp ⟨_,first⟩
  obtain ⟨_,j,rfl,_⟩ := (rectangle_lags _ _ _).mp ⟨_,last⟩
  exact e.2 (Nat.zero_le _) first last

/-- Waiting can reduce area, even though the moving envelope advances. -/
theorem area_floor (t : Nat) :
    35 ≤ (hull t t 0).width * (hull t t 0).height ∧
    (hull 29 29 0).width * (hull 29 29 0).height = 35 := by
  have w : 5 ≤ (hull t t 0).width := by simp [hull,west,east]; omega
  have h : 7 ≤ (hull t t 0).height := by simp [hull,north,south]; omega
  exact ⟨Nat.mul_le_mul w h,rfl⟩

/-- This minimum is attainable twice per cycle. The competitor may choose
any positive lag and drift and use any panel on the plane. -/
theorem optimal_area (t : Nat) :
    (∀ {p : Nat} {u : Cell} {W : Panel}, Rectangle band.word (291+t) p u W →
        35 ≤ W.width*W.height) ∧
    ((∃ p u W, Rectangle band.word (291+t) p u W ∧ W.width*W.height = 35) ↔
       (29 ≤ t%180 ∧ t%180 ≤ 54) ∨ (123 ≤ t%180 ∧ t%180 ≤ 148)) := by
  have e := smallest t t
  have char : (hull t t 0).width * (hull t t 0).height = 35 ↔
       (29 ≤ t%180 ∧ t%180 ≤ 54) ∨ (123 ≤ t%180 ∧ t%180 ≤ 148) := by
    have w : (hull t t 0).width = 5 ∨ (hull t t 0).width = 6 := by
      simp only [hull,west,east]; omega
    rcases w with h|h <;> rw [h] <;> simp only [hull,west,east,south,north] at h ⊢ <;> omega
  constructor
  · intro p u W r
    exact Nat.le_trans (area_floor t).1 (e.2 r r).2.2.2
  · constructor
    · rintro ⟨p,u,W,r,h⟩
      exact char.mp (Nat.le_antisymm (Nat.le_trans (e.2 r r).2.2.2 (Nat.le_of_eq h)) (area_floor t).1)
    · intro h
      exact ⟨180,(2,2),_,e.1 t (Nat.le_refl _) (Nat.le_refl _),char.mpr h⟩

end AtlasFrontier.Verified.LLLLLLRRRRLRL
