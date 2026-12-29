import Corner.Gap
import Eleven.Mirror

/-! Transfer exact sets of lags, displacements and starts by reflection
in the north-south axis. -/
namespace AtlasFrontier.Mirror
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] orbit
variable (w : Word) (v : Cell) (q T : Nat)

@[simp] theorem twice : word (word w) = w := by
  have e : turn ∘ turn = id := by funext r; cases r <;> rfl
  simp [word,List.map_map,e]

theorem rectangle_iff :
    (∃ W, Rectangle (word w) T q v W) ↔ ∃ W, Rectangle w T q (cell v) W := by
  constructor
  · rintro ⟨W,h⟩
    exact ⟨panel W,by simpa using rectangle h⟩
  · rintro ⟨W,h⟩
    exact ⟨panel W,by simpa using rectangle h⟩

private theorem moved (a b : Cell) :
    cell a = shift v 1 (cell b) ↔ a = shift (cell v) 1 b := by
  constructor <;> intro e <;> simpa [shift_cell] using congrArg cell e

private theorem facing (a b : Side) : heading a = heading b ↔ a = b := by
  cases a <;> cases b <;> simp [heading]

theorem position_iff :
    Translation.Positions (word w) v q T ↔ Translation.Positions w (cell v) q T := by
  simp only [Translation.Positions,blank,state,moved]

theorem pose_iff :
    Translation.Poses (word w) v q T ↔ Translation.Poses w (cell v) q T := by
  simp only [Translation.Poses,blank,state,moved,facing]

theorem event_iff :
    Translation.Events (word w) v q T ↔ Translation.Events w (cell v) q T := by
  simp only [Translation.Events,blank,state,State.observe,State.read,translate,
    Reading.mk.injEq,moved,facing,involution]

theorem relative (t : Nat) : relativeTurn (word w) t = turn (relativeTurn w t) := by
  have h : (orbit w t).read < w.turns.length := orbit_symbol_lt w t _
  simp only [relativeTurn,blank,state,State.read,involution]
  unfold State.read at h
  simp only [word,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

theorem turns_iff :
    (∀ t, T ≤ t → relativeTurn (word w) (t+q) = relativeTurn (word w) t) ↔
    (∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) := by
  have inj (a b : Rotor) : turn a = turn b ↔ a = b := by
    cases a <;> cases b <;> simp [turn]
  simp only [relative,inj]

end AtlasFrontier.Mirror
