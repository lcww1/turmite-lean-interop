import SingleRight.Trace
import SingleRight.Flexibility
import SingleRight.Rectangles
import Corner.Reflection

/-! The phase-zero L^k R family and its mirror. See SINGLE-RIGHT.md.
Times count completed moves and positions are departure sites. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

/-- Exact onsets for all positive lags and all signed displacements.
v is expressed in the coordinates of the walk being tested. -/
structure Clocks (w : Word) (k : Nat) (orient : Cell → Cell) : Prop where
  position : ∀ T q v, 0 < q → (Translation.Positions w v q T ↔
      pathStart k ≤ T ∧ Allowed k q (orient v))
  pose : ∀ T q v, 0 < q → (Translation.Poses w v q T ↔
      eventStart k ≤ T ∧ Allowed k q (orient v))
  turns : ∀ T q, 0 < q → ((∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔
      eventStart k ≤ T ∧ period k ∣ q)
  events : ∀ T q v, 0 < q → (Translation.Events w v q T ↔
      eventStart k ≤ T ∧ Allowed k q (orient v))
  rectangles : ∀ T q v, 0 < q → ((∃ W, Rectangle w T q v W) ↔
      entry k ≤ T ∧ Allowed k q (orient v))

theorem clocks (k : Nat) (hk : 3 ≤ k) : Clocks (rule k) k id := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at h
  subst k
  exact ⟨position_lags u,pose_lags u,turn_lags u,event_lags u,rectangle_lags u⟩

/-- R^k L has displacement (2,−2) per period, in north-positive coordinates. -/
theorem reflected (k : Nat) (hk : 3 ≤ k) : Clocks (Mirror.word (rule k)) k Mirror.cell := by
  have f := clocks k hk
  exact ⟨fun T q v h => (Mirror.position_iff _ _ _ _).trans (f.position T q _ h),
    fun T q v h => (Mirror.pose_iff _ _ _ _).trans (f.pose T q _ h),
    fun T q h => (Mirror.turns_iff _ _ _).trans (f.turns T q h),
    fun T q v h => (Mirror.event_iff _ _ _ _).trans (f.events T q _ h),
    fun T q v h => (Mirror.rectangle_iff _ _ _ _).trans (f.rectangles T q _ h)⟩

/-- The exact least period, visit minimum and flexible outcome on the whole path. -/
theorem classified (k : Nat) (hk : 3 ≤ k) :
    Classified (band k) TurmiteInterop.blank (eventStart k) (period k) (k-1) true := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at h
  subst k
  exact classify u _ (by unfold pathStart eventStart; omega)

/-- Every multiple has a smallest rectangle at the first possible clock. -/
theorem tight (k : Nat) (hk : 3 ≤ k) (n : Nat) :
    Rectangle (rule k) (entry k) (period k*(n+1)) (advance (n+1)) (panel n) ∧
    ∀ W, Rectangle (rule k) (entry k) (period k*(n+1)) (advance (n+1)) W →
      ∀ z, (panel n).Inside z → W.Inside z := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at h
  subst k
  exact ⟨at_entry u n,fun _ => contains_panel u n⟩

/- Exact range of the family formula. At k = 0 and 1 the predicted
displacement fails at the claimed start. At k = 2 it already holds one
step earlier, contradicting the claimed sharp threshold. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem clocks_iff (k : Nat) : Clocks (rule k) k id ↔ 3 ≤ k := by
  refine ⟨?_,clocks k⟩
  intro c
  have pos : 0 < period k := by unfold period; omega
  have p := c.position (pathStart k) (period k) delta pos
  have h := p.mpr ⟨Nat.le_refl _,allowed k⟩
  have e := h _ (Nat.le_refl _)
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases cases with rfl | rfl | rfl | done
  · exact False.elim ((by decide +kernel :
      (track 0 10).cell ≠ shift delta 1 (track 0 6).cell) e)
  · exact False.elim ((by decide +kernel :
      (track 1 50).cell ≠ shift delta 1 (track 1 30).cell) e)
  · have earlier : Translation.Positions (rule 2) delta (period 2) 53 := by
      intro t ht
      by_cases eq : t = 53
      · subst t
        exact (by decide +kernel : (track 2 89).cell = shift delta 1 (track 2 53).cell)
      exact h t (by unfold pathStart; omega)
    have bad := ((c.position 53 _ _ pos).mp earlier).1
    exact False.elim ((by decide : ¬ pathStart 2 ≤ 53) bad)
  · exact done

end AtlasFrontier.SingleRight
