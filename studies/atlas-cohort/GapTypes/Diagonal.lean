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
  unitStep : Int
  left : Int
  bottom : Int
  limit : Int
  /-- Measure X along the physical vertical axis and Y along the
  horizontal one. The signs still name the physical drift. -/
  swap : Bool := false
  /-- Positive physical step ratios, each stored minus one. -/
  extraX : Nat := 0
  extraY : Nat := 0

namespace Diagonal
variable (a : Diagonal)

/-- For physical step sizes step*sx and step*sy, weight each signed
axis by the other ratio. This preserves rectangular order and gives
a common increment. We never invert this map on the integer lattice. -/
def sx : Int := a.extraX + (1 : Int)
def sy : Int := a.extraY + (1 : Int)
def u := a.unitStep*a.sx*a.sy
def wx := if a.swap then a.sx else a.sy
def wy := if a.swap then a.sy else a.sx
theorem wx_pos : 0 < a.wx := by unfold wx sx sy; split <;> omega
theorem wy_pos : 0 < a.wy := by unfold wy sx sy; split <;> omega

def rawX (z : Cell) :=
  if a.swap then (if a.north then z.2 else -z.2) else (if a.east then z.1 else -z.1)
def rawY (z : Cell) :=
  if a.swap then (if a.east then z.1 else -z.1) else (if a.north then z.2 else -z.2)
def X (z : Cell) := a.rawX z * a.wx
def Y (z : Cell) := a.rawY z * a.wy
def d : Cell :=
  (if a.east then a.unitStep*a.sx else -(a.unitStep*a.sx),
   if a.north then a.unitStep*a.sy else -(a.unitStep*a.sy))
def Q (z : Cell) := a.left ≤ a.X z ∧ a.bottom ≤ a.Y z
def idle (z : Cell) := a.limit < a.X z-a.Y z
def rawHigh (B : Panel) :=
  if a.swap then (if a.north then B.south+B.height-1 else -B.south)
  else (if a.east then B.west+B.width-1 else -B.west)
def rawLow (B : Panel) :=
  if a.swap then (if a.east then B.west else -(B.west+B.width-1))
  else (if a.north then B.south else -(B.south+B.height-1))

def high (B : Panel) := a.rawHigh B * a.wx
def low (B : Panel) := a.rawLow B * a.wy

instance (z : Cell) : Decidable (a.Q z) := by unfold Q; infer_instance
instance (z : Cell) : Decidable (a.idle z) := by unfold idle; infer_instance

@[simp] theorem dx (k : Nat) (z : Cell) :
    a.X (shift a.d k z) = a.X z + k*a.u := by
  unfold X rawX wx d u
  cases a.swap <;> cases a.east <;> cases a.north <;>
    simp [shift,Int.mul_neg,Int.neg_add,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

@[simp] theorem dy (k : Nat) (z : Cell) :
    a.Y (shift a.d k z) = a.Y z + k*a.u := by
  unfold Y rawY wy d u
  cases a.swap <;> cases a.east <;> cases a.north <;>
    simp [shift,Int.mul_neg,Int.neg_add,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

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
  have hx' : a.X y ≤ a.X z := by unfold idle at *; omega
  have hy' : a.Y z ≤ a.Y x := by unfold idle at *; omega
  clear ax ay az
  rw [X,X,Int.mul_le_mul_right a.wx_pos] at highX hx'
  rw [Y,Y,Int.mul_le_mul_right a.wy_pos] at lowY hy'
  cases sw : a.swap <;> cases e : a.east <;> cases n : a.north <;>
    simp only [rawX,rawY,sw,e,n,Panel.Inside,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

private theorem rawBound {V : Panel} {z : Cell} (hz : V.Inside z) :
    a.rawX z ≤ a.rawHigh V ∧ a.rawLow V ≤ a.rawY z := by
  cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
    simp [rawX,rawY,rawHigh,rawLow,sw,ex,ny,Panel.Inside] at * <;> omega

theorem bound {V : Panel} {z : Cell} (hz : V.Inside z) :
    a.X z ≤ a.high V ∧ a.low V ≤ a.Y z := by
  have h := a.rawBound hz
  exact ⟨Int.mul_le_mul_of_nonneg_right h.1 (Int.le_of_lt a.wx_pos),
         Int.mul_le_mul_of_nonneg_right h.2 (Int.le_of_lt a.wy_pos)⟩

theorem closed (L H : Int) :
    BoxClosed (fun z => L ≤ a.Y z ∧ a.X z ≤ H ∧ a.Q z) := by
  intro b c e f z hb hc he hf h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have i := Int.le_of_lt (show 0 < a.sx by unfold sx;omega)
  have j := Int.le_of_lt (show 0 < a.sy by unfold sy;omega)
  have := Int.mul_le_mul_of_nonneg_right h₁ j
  have := Int.mul_le_mul_of_nonneg_right h₂ j
  have := Int.mul_le_mul_of_nonneg_right h₃ i
  have := Int.mul_le_mul_of_nonneg_right h₄ i
  cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
    simp only [Q,X,Y,wx,wy,rawX,rawY,sw,ex,ny,Bool.false_eq_true,ite_false,ite_true,
      Int.neg_mul] at * <;> omega

variable {w : Word} {T p : Nat} {B : Panel}

private theorem rawPeakX (hp : 0 < p) (h : Hull w T p B) :
    ∃ i, i < p ∧ a.rawX (orbit w (T+i)).cell = a.rawHigh B := by
  have start := h.cover 0 hp
  have endpt : ∃ z, B.Inside z ∧ a.rawX z = a.rawHigh B := by
    refine ⟨(if a.east then B.west+B.width-1 else B.west,
             if a.north then B.south+B.height-1 else B.south),?_⟩
    cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
      simp [Panel.Inside,rawX,rawHigh,sw,ex,ny] at * <;> omega
  obtain ⟨z,hz,e⟩ := endpt
  apply Classical.byContradiction
  intro no
  have value : a.rawX z < a.rawHigh B := by
    refine h.minimal (fun z => a.rawX z < a.rawHigh B) ?_ ?_ _ hz
    · intro b c f g y hb hc hf hg hy
      cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;> simp only [Between,rawX,sw,ex,ny,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
    · intro i hi
      have ne : a.rawX (orbit w (T+i)).cell ≠ a.rawHigh B := fun eq => no ⟨i,hi,eq⟩
      have := (a.rawBound (h.cover i hi)).1; omega
  omega

private theorem rawTroughY (hp : 0 < p) (h : Hull w T p B) :
    ∃ i, i < p ∧ a.rawY (orbit w (T+i)).cell = a.rawLow B := by
  have start := h.cover 0 hp
  have endpt : ∃ z, B.Inside z ∧ a.rawY z = a.rawLow B := by
    refine ⟨(if a.east then B.west else B.west+B.width-1,
             if a.north then B.south else B.south+B.height-1),?_⟩
    cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;>
      simp [Panel.Inside,rawY,rawLow,sw,ex,ny] at * <;> omega
  obtain ⟨z,hz,e⟩ := endpt
  apply Classical.byContradiction
  intro no
  have value : a.rawLow B < a.rawY z := by
    refine h.minimal (fun z => a.rawLow B < a.rawY z) ?_ ?_ _ hz
    · intro b c f g y hb hc hf hg hy
      cases sw : a.swap <;> cases ex : a.east <;> cases ny : a.north <;> simp only [Between,rawY,sw,ex,ny,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
    · intro i hi
      have ne : a.rawY (orbit w (T+i)).cell ≠ a.rawLow B := fun eq => no ⟨i,hi,eq⟩
      have := (a.rawBound (h.cover i hi)).2; omega
  omega

theorem peakX (hp : 0 < p) (h : Hull w T p B) :
    ∃ i, i < p ∧ a.X (orbit w (T+i)).cell = a.high B := by
  obtain ⟨i,hi,e⟩ := a.rawPeakX hp h
  exact ⟨i,hi,congrArg (· * a.wx) e⟩

theorem troughY (hp : 0 < p) (h : Hull w T p B) :
    ∃ i, i < p ∧ a.Y (orbit w (T+i)).cell = a.low B := by
  obtain ⟨i,hi,e⟩ := a.rawTroughY hp h
  exact ⟨i,hi,congrArg (· * a.wy) e⟩

end Diagonal
end AtlasFrontier.LastFailure
