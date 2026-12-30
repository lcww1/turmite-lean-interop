import LastFailure.Complexity

/-! The first observation clock forces a conflict, even when no pose
discrepancy was supplied. Work at positive time on the ordinary blank walk. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {p t : Nat} {d : Cell}

private theorem undo_move (x y : Cell) (h : Side)
    (eq : neighbour y h = shift d 1 (neighbour x h)) : y = shift d 1 x := by
  cases h <;> simp [neighbour,shift,Prod.ext_iff] at * <;> omega

private theorem undo_turn (a : Rotor) (x y : Side)
    (eq : Parity.turn a x = Parity.turn a y) : x = y := by
  cases a <;> cases x <;> cases y <;> first | rfl | contradiction

private theorem undo_write {x y n : Nat} (hx : x < n) (hy : y < n)
    (eq : (x+1)%n = (y+1)%n) : x = y := by
  have wrap {a : Nat} (h : a < n) :
      (a+1)%n = if a+1 = n then 0 else a+1 := by
    split
    · next e => rw [e,Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega)
  rw [wrap hx,wrap hy] at eq
  split at eq <;> split at eq <;> omega

/-- Two matching arrivals determine aligned predecessors. -/
theorem predecessor_position (tr : Translation.Events w d p (t+1)) :
    (orbit w (t+p)).cell = shift d 1 (orbit w t).cell := by
  have e := tr _ (Nat.le_refl _)
  rw [Nat.add_right_comm] at e
  have h : (orbit w (t+p+1)).heading = (orbit w (t+1)).heading := congrArg Reading.heading e
  have pos : (orbit w (t+p+1)).cell = shift d 1 (orbit w (t+1)).cell := congrArg Reading.cell e
  have landed (i : Nat) : (orbit w (i+1)).cell = neighbour (orbit w i).cell (orbit w (i+1)).heading := by simp only [orbit,step]
  rw [landed,landed] at pos
  rw [h] at pos
  exact undo_move _ _ _ pos

/-- At any exact positive onset the cell just left is a phase conflict.
The previous observation would otherwise also agree, by reversibility
of the local increment and the left/right turn. -/
theorem predecessor_conflict (tr : Translation.Events w d p (t+1))
    (first : ¬ Translation.Events w d p t) :
    (orbit w (t+1+p)).symbols (shift d 1 (orbit w t).cell) ≠
      (orbit w (t+1)).symbols (orbit w t).cell := by
  have aligned := predecessor_position tr
  intro same
  rw [← aligned,Nat.add_right_comm] at same
  have write (i : Nat) : (orbit w (i+1)).symbols (orbit w i).cell =
      ((orbit w i).read+1)%w.turns.length := by simp only [orbit,step,ite_true]
  rw [write,write] at same
  have read : (orbit w (t+p)).read = (orbit w t).read :=
    undo_write (orbit_symbol_lt w (t+p) _) (orbit_symbol_lt w t _) same
  have eq := tr _ (Nat.le_refl _)
  rw [Nat.add_right_comm] at eq
  have face : (orbit w (t+p+1)).heading = (orbit w (t+1)).heading := congrArg Reading.heading eq
  simp only [orbit,step,read] at face
  have head : (orbit w (t+p)).heading = (orbit w t).heading := undo_turn _ _ _ face
  apply first
  intro s hs
  rcases Nat.eq_or_lt_of_le hs with rfl|lt
  · simp only [State.observe,translate,aligned,read,head]
  exact tr s lt

end AtlasFrontier.LastFailure
