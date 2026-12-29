module

/-!
# Which highway periods survive a change of representation?

Standalone specification for Comparator. The first model uses a literal word
and positions. The second uses a finite control, phases and a repeating trace.
The statements below are targets only. Import TurmiteInterop for the proofs.
-/
@[expose] public section
set_option autoImplicit false

namespace TurmiteInterop

/-- Coordinates increase east and north. -/
abbrev Cell := Int × Int

/-- Incoming direction at the current cell. -/
inductive Side where
  | north | east | south | west
  deriving DecidableEq, Repr

/-- A quarter-turn relative to the incoming direction. -/
inductive Rotor where
  | left | right
  deriving DecidableEq, Repr

/-- The adjacent cell in direction d. -/
def neighbour (c : Cell) : Side → Cell
  | .north => (c.1, c.2+1) | .east => (c.1+1, c.2)
  | .south => (c.1, c.2-1) | .west => (c.1-1, c.2)

namespace Parity
/-- Turn left relative to the current heading. -/
def turnLeft : Side → Side
  | .north => .west | .west => .south | .south => .east | .east => .north

/-- Turn right relative to the current heading. -/
def turnRight : Side → Side
  | .north => .east | .east => .south | .south => .west | .west => .north

/-- Apply one instruction. -/
def turn : Rotor → Side → Side
  | .left, h => turnLeft h
  | .right, h => turnRight h
end Parity

/-- A nonempty list. Index zero fixes the background phase. -/
structure Word where
  turns : List Rotor
  nonempty : turns ≠ []

/-- Pose and a natural-number phase at every cell. See Valid. -/
structure State where
  cell : Cell
  heading : Side
  symbols : Cell → Nat

/-- Phase observed before the write. -/
def State.read (s : State) : Nat := s.symbols s.cell

/-- Read, turn, increment modulo the word length, and move.
The default for an invalid read is unreachable from a valid start. -/
def step (w : Word) (s : State) : State :=
  let old := s.read
  let h := Parity.turn (w.turns[old]?.getD .left) s.heading
  { cell := neighbour s.cell h, heading := h,
    symbols := fun c => if c = s.cell then (old+1) % w.turns.length else s.symbols c }

/-- The state after t physical moves, starting at s at time zero. -/
def walk (w : Word) (s : State) : Nat → State
  | 0 => s
  | t+1 => step w (walk w s t)

/-- Head position at departure t. -/
abbrev pos (w : Word) (s : State) (t : Nat) : Cell := (walk w s t).cell
/-- Heading at departure t, before the turn. -/
abbrev dir (w : Word) (s : State) (t : Nat) : Side := (walk w s t).heading
/-- Phase of z after t moves. -/
abbrev ink (w : Word) (s : State) (t : Nat) (z : Cell) : Nat := (walk w s t).symbols z
/-- Phase read at departure t. -/
abbrev old (w : Word) (s : State) (t : Nat) : Nat := (walk w s t).read
/-- Instruction at phase a. -/
def letter (w : Word) (a : Nat) : Rotor := w.turns[a]?.getD .left

/-- Every phase indexes the literal word. -/
def Valid (w : Word) (s : State) : Prop := ∀ c, s.symbols c < w.turns.length

/-- All cells outside a finite list have phase zero. -/
def Painted (s : State) : Prop := ∃ cs : List Cell, ∀ c, c ∉ cs → s.symbols c = 0

/-- Translate c by v. -/
def shift (v c : Cell) : Cell := (c.1 + v.1, c.2 + v.2)

/-- Every position from N onwards repeats after p moves displaced by v. -/
def Translates (w : Word) (s : State) (N p : Nat) (v : Cell) : Prop :=
  ∀ t, N ≤ t → pos w s (t+p) = shift v (pos w s t)

/-- Translation including the incoming direction and old phase read. -/
def Repeats (w : Word) (s : State) (A p : Nat) (v : Cell) : Prop :=
  ∀ t, A ≤ t → pos w s (t+p) = shift v (pos w s t)
    ∧ dir w s (t+p) = dir w s t ∧ old w s (t+p) = old w s t

/-- A positional highway has positive lag and nonzero drift. -/
def Highway (w : Word) (s : State) : Prop :=
  ∃ N p v, 0 < p ∧ v ≠ (0,0) ∧ Translates w s N p v

/-- A positive lag with some nonzero positional drift. -/
def PosPeriod (w : Word) (s : State) (p : Nat) : Prop :=
  0 < p ∧ ∃ v : Cell, v ≠ (0,0) ∧ ∃ N, Translates w s N p v

/-- p belongs to the given period set and is no larger than any member. -/
def LeastLag (period : Nat → Prop) (p : Nat) : Prop :=
  period p ∧ ∀ q, period q → p ≤ q

/-- The initial state with zero tape, facing north at the origin. -/
def blank : State := ⟨(0,0), .north, fun _ => 0⟩

end TurmiteInterop

namespace TurmiteInterop.Steady

/-- a square of the grid `ℤ^d` -/
abbrev Pos (d : Nat) := Fin d → Int

/-- the square `p`, moved by `v` -/
def shift {d : Nat} (p v : Pos d) : Pos d := fun i => p i + v i

/-- One head with `Q` states on a grid with `A` colours. What it does depends only on its state and on the colour of the square
it stands on. Each move changes every coordinate by at most one; staying is allowed. -/
structure Machine (d Q A : Nat) where
  next : Fin Q → Fin A → Fin Q
  write : Fin Q → Fin A → Fin A
  move : Fin Q → Fin A → Pos d
  unit : ∀ q a i, -1 ≤ move q a i ∧ move q a i ≤ 1

/-- A head position, internal state and complete tape. -/
structure Config (d Q A : Nat) where
  pos : Pos d
  state : Fin Q
  board : Pos d → Fin A

variable {d Q A : Nat}

/-- the colour under the head -/
def Config.read (c : Config d Q A) : Fin A := c.board c.pos

open Classical in
/-- Make a local update and move by the prescribed vector. -/
noncomputable def step (M : Machine d Q A) (c : Config d Q A) : Config d Q A where
  pos := shift c.pos (M.move c.state c.read)
  state := M.next c.state c.read
  board := fun p => if p = c.pos then M.write c.state c.read else c.board p

/-- the configuration after `t` steps -/
noncomputable def run (M : Machine d Q A) (c : Config d Q A) : Nat → Config d Q A
  | 0 => c
  | t + 1 => step M (run M c t)

/-- all squares have colour `bg`, except some inside a finite box -/
def FinitelyMany (c : Config d Q A) (bg : Fin A) : Prop :=
  ∃ R : Int, ∀ p : Pos d, (∃ i, R < p i ∨ p i < -R) → c.board p = bg

/-- From step `T` on, state, colour read and place repeat every `P` steps, the place moved by the same `v ≠ 0` each time. -/
def Highway (M : Machine d Q A) (c : Config d Q A) : Prop :=
  ∃ (T P : Nat) (v : Pos d), 0 < P ∧ (∃ i, v i ≠ 0) ∧ ∀ t, T ≤ t →
    (run M c (t + P)).state = (run M c t).state ∧ (run M c (t + P)).read = (run M c t).read ∧
    (run M c (t + P)).pos = shift (run M c t).pos v

/-- north, east, south, west -/
def dir (h : Fin 4) : Pos 2 := fun i =>
  match h, i with
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 0
  | 2, 0 => 0 | 2, 1 => -1
  | 3, 0 => -1 | 3, 1 => 0

/-- The ant with a word of turns, one for each colour: on colour `a` it turns right if `right a`, else left, raises the colour
by one (the last colour becomes the first), and moves one square ahead. The state is the direction it faces. -/
def ant (n : Nat) (right : Fin (n + 1) → Bool) : Machine 2 4 (n + 1) where
  next h a := if right a then h + 1 else h + 3
  write _ a := a + 1
  move h a := dir (if right a then h + 1 else h + 3)
  unit h a i := by
    generalize (if right a then h + 1 else h + 3) = k
    revert k i; decide

/-- Langton's ant: colour 0 (white) turns right, colour 1 (black) turns left -/
def langton : Machine 2 4 2 := ant 1 fun a => a == 0

/-- the square `(x, y)` -/
def sq (x y : Int) : Pos 2 := fun i => match i with | 0 => x | 1 => y

/-- the white grid, the ant at `(0, 0)` facing north -/
def white : Config 2 4 2 := ⟨sq 0 0, 0, fun _ => 0⟩

end TurmiteInterop.Steady

namespace TurmiteInterop

variable {n : Nat}

/-- Change pair coordinates to coordinates indexed by Fin 2. -/
def point (z : Cell) : Steady.Pos 2 := Steady.sq z.1 z.2
/-- Read the east and north coordinates. -/
def pair (u : Steady.Pos 2) : Cell := (u 0, u 1)
/-- Number headings clockwise, with north at zero. -/
def heading (d : Side) : Fin 4 := match d with
  | .north => 0 | .east => 1 | .south => 2 | .west => 3
/-- The finite control reads true at the right turns of w. -/
def right (w : Word) (a : Fin (n+1)) : Bool :=
  match letter w a.val with
  | .left => false
  | .right => true

/-- Encode a literal word of length n + 1 as a four-heading machine. -/
def machine (w : Word) (n : Nat) := Steady.ant n (right w)

/-- Encode the entire tape modulo n + 1 and preserve the pose. -/
def encode (s : State) (n : Nat) : Steady.Config 2 4 (n+1) where
  pos := point s.cell
  state := heading s.heading
  board u := Fin.ofNat (n+1) (s.symbols (pair u))

/-- The quantified tail of Steady.Highway with its period and vector exposed. -/
def Observed {Q A : Nat} (M : Steady.Machine 2 Q A) (c : Steady.Config 2 Q A)
    (p : Nat) (v : Steady.Pos 2) : Prop :=
  ∃ T, ∀ t, T ≤ t →
    (Steady.run M c (t+p)).state = (Steady.run M c t).state ∧
    (Steady.run M c (t+p)).read = (Steady.run M c t).read ∧
    (Steady.run M c (t+p)).pos = Steady.shift (Steady.run M c t).pos v

/-- Positive lag with some nonzero translation of the observed trace. -/
def ObsPeriod {Q A : Nat} (M : Steady.Machine 2 Q A) (c : Steady.Config 2 Q A)
    (p : Nat) : Prop :=
  0 < p ∧ ∃ u : Steady.Pos 2, (∃ i, u i ≠ 0) ∧ Observed M c p u

/-- Reverse the clockwise numbering. -/
def side (d : Fin 4) : Side :=
  if d = 0 then .north else if d = 1 then .east else if d = 2 then .south else .west

/-- Read a four-heading configuration as a literal-word state, without reducing any phase. -/
def decode (c : Steady.Config 2 4 (n+1)) : State :=
  ⟨pair c.pos, side c.state, fun z => (c.board (point z)).val⟩

end TurmiteInterop

namespace TurmiteInterop
variable {w : Word} {s : State} {n : Nat}

/-- The whole configuration agrees at every tick, including on infinite valid tapes. -/
theorem run_eq (len : w.turns.length = n+1) (ok : Valid w s) (t : Nat) :
    Steady.run (machine w n) (encode s n) t = encode (walk w s t) n := by sorry

/-- The reverse comparison starts with any configuration of the corresponding machine. -/
theorem run_decode (len : w.turns.length = n+1) (c : Steady.Config 2 4 (n+1)) (t : Nat) :
    decode (Steady.run (machine w n) c t) = walk w (decode c) t := by sorry

/-- The same lag p and vector v work for both tails. The starting times may differ. -/
theorem fixed_period_iff (len : w.turns.length = n+1) (ok : Valid w s)
    (paint : Painted s) {p : Nat} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0)) :
    (∃ N, Translates w s N p v) ↔ Observed (machine w n) (encode s n) p (point v) := by sorry

/-- Forgetting the traces and then minimising over positive lags preserves minimality. -/
theorem least_period_iff (len : w.turns.length = n+1)
    (ok : Valid w s) (paint : Painted s) (p : Nat) :
    LeastLag (PosPeriod w s) p ↔ LeastLag (ObsPeriod (machine w n) (encode s n)) p := by sorry

/-- A positional highway exists exactly when a state, read and position highway exists. -/
theorem highway_iff (len : w.turns.length = n+1) (ok : Valid w s) (paint : Painted s) :
    Highway w s ↔ Steady.Highway (machine w n) (encode s n) := by sorry

/-- With no highway, each absolute coordinate divided by time tends to zero. -/
theorem sublinear_of_no_highway (ok : Valid w s) (paint : Painted s) (no : ¬ Highway w s) :
    ∀ C : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t →
      C * (pos w s t).1.natAbs ≤ t ∧ C * (pos w s t).2.natAbs ≤ t := by sorry

end TurmiteInterop
