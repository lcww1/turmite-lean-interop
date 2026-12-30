import GapTypes.Spectrum

/-! Oriented coordinates for a nonzero diagonal displacement. In these
coordinates both axes advance by u at every cycle. A mark strictly beyond
the line X - Y = limit is separated from every read. To test whether it
is forced into a rectangle we need only its right and bottom edges. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false

structure Diagonal where
  east : Bool
  north : Bool
  u : Int
  left : Int
  bottom : Int
  limit : Int
  /-- Measure X along the physical vertical axis and Y along the
  horizontal one. The signs still name the physical drift. -/
  swap : Bool := false

namespace Diagonal
variable (a : Diagonal)

def X (z : Cell) :=
  if a.swap then (if a.north then z.2 else -z.2) else (if a.east then z.1 else -z.1)
def Y (z : Cell) :=
  if a.swap then (if a.east then z.1 else -z.1) else (if a.north then z.2 else -z.2)
def d : Cell := (if a.east then a.u else -a.u, if a.north then a.u else -a.u)
def Q (z : Cell) := a.left ≤ a.X z ∧ a.bottom ≤ a.Y z
def idle (z : Cell) := a.limit < a.X z-a.Y z
def high (B : Panel) :=
  if a.swap then (if a.north then B.south+B.height-1 else -B.south)
  else (if a.east then B.west+B.width-1 else -B.west)
def low (B : Panel) :=
  if a.swap then (if a.east then B.west else -(B.west+B.width-1))
  else (if a.north then B.south else -(B.south+B.height-1))

instance (z : Cell) : Decidable (a.Q z) := by unfold Q; infer_instance
instance (z : Cell) : Decidable (a.idle z) := by unfold idle; infer_instance

@[simp] theorem dx (k : Nat) (z : Cell) :
    a.X (shift a.d k z) = a.X z + k*a.u := by
  unfold X d
  cases a.swap <;> cases a.east <;> cases a.north <;> simp [shift,Int.mul_neg] <;> omega

@[simp] theorem dy (k : Nat) (z : Cell) :
    a.Y (shift a.d k z) = a.Y z + k*a.u := by
  unfold Y d
  cases a.swap <;> cases a.east <;> cases a.north <;> simp [shift,Int.mul_neg] <;> omega

@[simp] theorem line (k : Nat) (z : Cell) : a.idle (shift a.d k z) ↔ a.idle z := by
  simp only [idle,dx,dy]
  omega

theorem forward {z : Cell} (pos : 0 < a.u) (h : a.Q z) (k : Nat) :
    a.Q (shift a.d k z) := by
  have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt pos)
  simp only [Q,dx,dy] at h ⊢
  omega

theorem scaled (m k : Nat) (z : Cell) : shift (scale a.d m) k z = shift a.d (k*m) z := by
  simp [shift,scale,Int.mul_assoc]

theorem between {V : Panel} {x y z : Cell} (hx : V.Inside x) (hy : V.Inside y)
    (ax : ¬ a.idle x) (ay : ¬ a.idle y) (az : a.idle z)
    (highX : a.X z ≤ a.X x) (lowY : a.Y y ≤ a.Y z) : V.Inside z := by
  cases sw : a.swap <;> cases e : a.east <;> cases n : a.north <;>
    simp only [idle,X,Y,sw,e,n,Panel.Inside,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem bound {V : Panel} {z : Cell} (hz : V.Inside z) :
    a.X z ≤ a.high V ∧ a.low V ≤ a.Y z := by
  cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
    simp [X,Y,high,low,sw,ex,ny,Panel.Inside] at * <;> omega

theorem closed (L H : Int) :
    BoxClosed (fun z => L ≤ a.Y z ∧ a.X z ≤ H ∧ a.Q z) := by
  intro b c e f z hb hc he hf h
  cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
    simp only [Q,X,Y,sw,ex,ny,Bool.false_eq_true,ite_false,ite_true,Between] at * <;> omega

variable {w : Word} {T p : Nat} {B : Panel}

theorem peakX (hp : 0 < p) (h : Hull w T p B) :
    ∃ i, i < p ∧ a.X (orbit w (T+i)).cell = a.high B := by
  have start := h.cover 0 hp
  have endpt : ∃ z, B.Inside z ∧ a.X z = a.high B := by
    refine ⟨(if a.east then B.west+B.width-1 else B.west,
             if a.north then B.south+B.height-1 else B.south),?_⟩
    cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
      simp [Panel.Inside,X,high,sw,ex,ny] at * <;> omega
  obtain ⟨z,hz,e⟩ := endpt
  apply Classical.byContradiction
  intro no
  have value : a.X z < a.high B := by
    refine h.minimal (fun z => a.X z < a.high B) ?_ ?_ _ hz
    · intro b c f g y hb hc hf hg hy
      cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;> simp only [Between,X,sw,ex,ny,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
    · intro i hi
      have ne : a.X (orbit w (T+i)).cell ≠ a.high B := fun eq => no ⟨i,hi,eq⟩
      have := (a.bound (h.cover i hi)).1; omega
  omega

theorem troughY (hp : 0 < p) (h : Hull w T p B) :
    ∃ i, i < p ∧ a.Y (orbit w (T+i)).cell = a.low B := by
  have start := h.cover 0 hp
  have endpt : ∃ z, B.Inside z ∧ a.Y z = a.low B := by
    refine ⟨(if a.east then B.west else B.west+B.width-1,
             if a.north then B.south else B.south+B.height-1),?_⟩
    cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
      simp [Panel.Inside,Y,low,sw,ex,ny] at * <;> omega
  obtain ⟨z,hz,e⟩ := endpt
  apply Classical.byContradiction
  intro no
  have value : a.low B < a.Y z := by
    refine h.minimal (fun z => a.low B < a.Y z) ?_ ?_ _ hz
    · intro b c f g y hb hc hf hg hy
      cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;> simp only [Between,Y,sw,ex,ny,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
    · intro i hi
      have ne : a.Y (orbit w (T+i)).cell ≠ a.low B := fun eq => no ⟨i,hi,eq⟩
      have := (a.bound (h.cover i hi)).2; omega
  omega

end Diagonal
end AtlasFrontier.LastFailure
