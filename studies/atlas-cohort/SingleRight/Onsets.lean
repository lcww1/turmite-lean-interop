import SingleRight.Certificate
import Corner
import Corner.Turns

/-! Sharp thresholds for the prescribed lag, and a corner obstruction
valid for every positive lag, displacement and full rectangle. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local irreducible] orbit
set_option maxRecDepth 4096

theorem events_iff (u T : Nat) :
    Translation.Events (rule (u+3)) delta (period (u+3)) T ↔ eventStart (u+3) ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ pathStart (u+3)
    · have eq := h _ early
      rw [(fork u).1,(fork u).2] at eq
      have bad := congrArg Reading.heading eq
      contradiction
    unfold eventStart pathStart at *
    omega
  · intro lo t ht
    by_cases start : t = eventStart (u+3)
    · subst t
      rw [(join u).1,(join u).2.1]
      rfl
    exact (rectangle u).readings t (by unfold entry eventStart at *; omega)

theorem poses_iff (u T : Nat) :
    Translation.Poses (rule (u+3)) delta (period (u+3)) T ↔ eventStart (u+3) ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ pathStart (u+3)
    · have a := congrArg Reading.heading (fork u).1
      have b := congrArg Reading.heading (fork u).2
      have bad := b.symm.trans (((h _ early).2).trans a)
      contradiction
    unfold eventStart pathStart at *
    omega
  · intro lo t ht
    have e := (events_iff u T).mpr lo t ht
    exact ⟨congrArg Reading.cell e,congrArg Reading.heading e⟩

theorem positions_iff (u T : Nat) :
    Translation.Positions (rule (u+3)) delta (period (u+3)) T ↔ pathStart (u+3) ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ pathStart (u+3)-1
    · have e := h _ early
      rw [(before u).1,(before u).2] at e
      exact False.elim ((by decide : (-1,-2) ≠ shift delta 1 (1,-2)) e)
    omega
  · intro lo t ht
    by_cases start : t = pathStart (u+3)
    · subst t
      have a : (track (u+3) (pathStart (u+3))).cell = (1,-1) := congrArg Reading.cell (fork u).1
      rw [a]
      exact congrArg Reading.cell (fork u).2
    exact ((poses_iff u t).mpr (by unfold eventStart pathStart at *; omega) t (Nat.le_refl _)).1

theorem turns_iff (u T : Nat) :
    (∀ t, T ≤ t → relativeTurn (rule (u+3)) (t+period (u+3)) =
      relativeTurn (rule (u+3)) t) ↔ eventStart (u+3) ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ pathStart (u+3)
    · have e := h _ early
      have a : (track (u+3) (pathStart (u+3))).read = u+3 := congrArg Reading.symbol (fork u).1
      have b : (track (u+3) (pathStart (u+3)+period (u+3))).read = u :=
        congrArg Reading.symbol (fork u).2
      unfold relativeTurn at e
      rw [a,b] at e
      have bad := (left (show u < u+3 by omega)).symm.trans (e.trans (right _))
      contradiction
    unfold eventStart pathStart at *
    omega
  · intro lo t ht
    have e : (track (u+3) (t+period (u+3))).read = (track (u+3) t).read :=
      congrArg Reading.symbol ((events_iff u T).mpr lo t ht)
    unfold relativeTurn
    rw [e]

theorem any_rectangle (u : Nat) {T q : Nat} {v : Cell} {W : Panel}
    (r : Rectangle (rule (u+3)) T q v W) : entry (u+3) ≤ T := by
  refine Rectangle.corner_bound_projected (u := 2) (z := (1,-1)) (a := entry (u+3)+1)
    (b := eventStart (u+3)) (fun z => -z.1) (by simp [shift,Int.mul_neg]) rfl (by decide)
    (events_iff u) (rectangle u) ?_ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ r
  · change (track (u+3) _).symbols (-1,-3) ≠ (track (u+3) _).symbols (1,-1)
    rw [(join u).2.2.1,(join u).2.2.2]
    omega
  · rw [(checkpoints u).2.1]
  · exact congrArg (fun x : Reading => x.cell.2) (join u).1
  all_goals simp only [entry,eventStart,period] <;> omega

end AtlasFrontier.SingleRight
