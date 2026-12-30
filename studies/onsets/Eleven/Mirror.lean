module

public import Eleven.Rectangle

@[expose] public section


/-! Reflection in the north-south axis exchanges L and R. Both formal
walks use north-positive y. The external CSV instead numbers rows down. -/
namespace AtlasFrontier.Mirror
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

def cell (z : Cell) : Cell := (-z.1,z.2)

def heading : Side → Side
  | .north => .north
  | .east => .west
  | .south => .south
  | .west => .east

def turn : Rotor → Rotor
  | .left => .right
  | .right => .left

def word (w : Word) : Word := ⟨w.turns.map turn,by simpa using w.nonempty⟩
def state (s : State) : State := ⟨cell s.cell,heading s.heading,fun z => s.symbols (cell z)⟩

@[simp] theorem involution (x : Cell) : cell (cell x) = x := by simp [cell]

theorem shift_cell (v : Cell) (k : Nat) (z : Cell) :
    cell (shift v k z) = shift (cell v) k (cell z) := by
  simp [cell,shift,Int.mul_neg,Int.neg_add]

private theorem turns (r : Rotor) (d : Side) :
    Parity.turn (turn r) (heading d) = heading (Parity.turn r d) := by
  cases r <;> cases d <;> rfl

private theorem movement (z : Cell) (d : Side) :
    neighbour (cell z) (heading d) = cell (neighbour z d) := by
  cases d <;> simp [neighbour,cell,heading] <;> omega

theorem advance {w : Word} {s : State} (h : s.read < w.turns.length) :
    step (word w) (state s) = state (step w s) := by
  have read : (state s).read = s.read := by simp [state,State.read]
  have len : (word w).turns.length = w.turns.length := List.length_map turn
  have action : ((word w).turns[s.read]?).getD .left =
      turn ((w.turns[s.read]?).getD .left) := by
    simp only [word,List.getElem?_map,List.getElem?_eq_getElem h]
    rfl
  have tape : (fun c => if c = cell s.cell then (s.read+1) % w.turns.length else s.symbols (cell c)) =
      (fun c => if cell c = s.cell then (s.read+1) % w.turns.length else s.symbols (cell c)) := by
    funext c
    have eq : cell c = s.cell ↔ c = cell s.cell := by
      constructor <;> intro e <;> simpa using congrArg cell e
    simp only [eq]
  unfold step
  simp only [action,read,len,show (state s).heading = heading s.heading from rfl,turns]
  unfold state
  simp only [movement,tape]

/-- Exact blank trajectory, including every tape cell at every physical clock. -/
theorem blank (w : Word) (t : Nat) : orbit (word w) t = state (orbit w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,orbit,ih]
    exact advance (orbit_symbol_lt w t _)

def panel (W : Panel) : Panel := ⟨1-W.west-W.width,W.south,W.width,W.height⟩

theorem contains (W : Panel) (z : Cell) : (panel W).Inside z ↔ W.Inside (cell z) := by
  simp [Panel.Inside,panel,cell]
  omega

/-- Transport all four rectangle conditions by reflecting the rule,
the complete walk, the displacement and the rectangle together. -/
theorem rectangle {w : Word} {T p : Nat} {v : Cell} {W : Panel} (r : Rectangle w T p v W) :
    Rectangle (word w) T p (cell v) (panel W) := by
  have movement : cell v ≠ (0,0) := by
    intro eq
    apply r.moves
    rw [← involution v,eq]
    rfl
  refine ⟨r.positive,movement,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [contains,blank]
    simpa only [state,involution] using r.inside j hj
  · rw [blank,blank]
    simp only [state,r.cell,shift_cell]
  · rw [blank,blank]
    exact congrArg heading r.heading
  · intro z hz hnext
    rw [contains] at hz hnext
    rw [shift_cell,involution] at hnext
    rw [blank,blank]
    simp only [state,shift_cell,involution]
    exact r.overlap _ hz hnext
  · intro z hz hnext
    rw [contains] at hz hnext
    rw [shift_cell,involution] at hnext
    rw [blank]
    exact r.leading _ hz hnext
  · intro z hz k hnext
    rw [contains] at hz hnext
    rw [shift_cell,involution] at hnext
    rw [blank]
    simp only [state,shift_cell,involution]
    exact r.ahead _ hz k hnext

end AtlasFrontier.Mirror
