import TurmiteInterop.Itinerary

/-! Every turn switches axes. Interior visits therefore need one
incident horizontal edge and one incident vertical edge. A boundary
term accounts for the first heading and the last landing. -/
namespace AtlasFrontier.GainSixtyFour.Axis
open TurmiteInterop Itinerary
set_option autoImplicit false
attribute [local irreducible] walk

/-- True denotes a horizontal edge. -/
def horizontal : Side → Bool
  | .east | .west => true
  | _ => false

def lo (axis : Bool) (z : Cell) :=
  if axis then (z.1 - 1,z.2) else (z.1,z.2 - 1)

def hi (axis : Bool) (z : Cell) :=
  if axis then (z.1 + 1,z.2) else (z.1,z.2 + 1)

/-- Deficit for one occurrence of the centre, surplus for its neighbours. -/
def weight (axis : Bool) (z p : Cell) : Int :=
  (if lo axis z = p then 1 else 0) + (if hi axis z = p then 1 else 0) -
    (if z = p then 1 else 0)

private theorem edge (z p : Cell) (d : Side) :
    0 ≤ weight (horizontal d) z p + weight (horizontal d) z (neighbour p d) := by
  cases d <;> simp only [weight,horizontal,lo,hi,neighbour,ite_true,Bool.false_eq_true,
    ite_false,Prod.ext_iff] <;> omega

theorem alternates (w : Word) (s : State) (n : Nat) :
    horizontal (dir w s (n+1)) = !horizontal (dir w s n) := by
  rw [next_dir]
  cases letter w (old w s n) <;> cases dir w s n <;> rfl

def boundary (axis : Bool) (z : Cell) (s : State) : Int :=
  if horizontal s.heading = axis then weight axis z s.cell else 0

private theorem step (axis : Bool) (z : Cell) (w : Word) (s : State) (n : Nat) :
    boundary axis z (walk w s n) ≤
    weight axis z (pos w s n) + boundary axis z (walk w s (n+1)) := by
  change (if horizontal (dir w s n) = axis then weight axis z (pos w s n) else 0) ≤
    _ + (if horizontal (dir w s (n+1)) = axis then weight axis z (pos w s (n+1)) else 0)
  by_cases same : horizontal (dir w s (n+1)) = axis
  · have other : horizontal (dir w s n) ≠ axis := by
      rw [alternates] at same
      cases axis <;> cases h : horizontal (dir w s n) <;> simp_all
    rw [ite_eq_right other,ite_eq_left same,next_pos]
    exact same ▸ edge z (pos w s n) (dir w s (n+1))
  have other : horizontal (dir w s n) = axis := by
    rw [alternates] at same
    cases axis <;> cases h : horizontal (dir w s n) <;> simp_all
  rw [ite_eq_left other,ite_eq_right same,Int.add_zero]
  exact Int.le_refl _

/-- Bound the centre count by the two adjacent counts, including the
signed corrections that make this valid for any finite path segment. -/
theorem balance (axis : Bool) (z : Cell) (w : Word) (s : State) (n : Nat) :
    (rank (pos w s) z n : Int) + boundary axis z s ≤
      rank (pos w s) (lo axis z) n + (rank (pos w s) (hi axis z) n : Int) +
        boundary axis z (walk w s n) := by
  induction n with
  | zero => simp [rank,walk]
  | succ n ih =>
    have h := step axis z w s n
    unfold weight at h
    rw [rank,rank,rank]
    split <;> split <;> split <;> simp_all only [ite_true,ite_false] <;> omega

theorem off (a : Bool) (z : Cell) {s : State}
    (low : lo a z ≠ s.cell) (high : hi a z ≠ s.cell) (away : z ≠ s.cell) :
    boundary a z s = 0 := by
  simp [boundary,weight,low,high,away]

theorem neighbours (axis : Bool) (z : Cell) (w : Word) (s : State) (n : Nat)
    (before : boundary axis z s = 0) (after : boundary axis z (walk w s n) = 0) :
    rank (pos w s) z n ≤ rank (pos w s) (lo axis z) n + rank (pos w s) (hi axis z) n := by
  have := balance axis z w s n
  omega

end AtlasFrontier.GainSixtyFour.Axis
