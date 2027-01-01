import Lost260.Windows
import GapBlank.Envelope

/-! A boundary on stationary ink gives a necessary condition for
each common site. The bound uses both ends of the ordered comparison. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

def highAt (i : Nat) : Int :=
  if i < 1121 then -124 else if i < 1219 then -123 else if i < 1483 then -122
  else if i < 1649 then -120 else if i < 1747 then -119 else -118
def lowAt (i : Nat) : Int :=
  if i < 959 then 249 else if i < 965 then 250 else if i < 1223 then 251
  else if i < 1483 then 252 else if i < 1487 then 253 else if i < 1493 then 254 else 255

variable {T i m : Nat} {z : Cell}

theorem sides (c : ArrivalWithMarks T) (h : Direct i) :
    axis.Edges band.word (T+i) 264 (highAt i) (lowAt i) := by
  have ok : ((List.range' 955 796).all fun t =>
      decide (1229 ≤ t ∧ t < 1483) || plan.any fun g =>
        decide (g.lo ≤ t%264 ∧ t%264 < g.stop ∧
          axis.high g.box + (t/264 : Nat)*axis.u = highAt t ∧
          axis.low g.box + (t/264 : Nat)*axis.u = lowAt t)) = true := by decide +kernel
  unfold Direct at h
  have e := List.all_eq_true.mp ok i (List.mem_range'.mpr ⟨i-955,by omega,by omega⟩)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at e
  rcases e with no|⟨g,mem,l,u,x,y⟩
  · omega
  have b := (edges (a:=axis) (solver c).phase.positive ((solver c).hulls g mem _ l u)).later
    (fun t ht => (solver c).tail.tr t (by omega)) (i/264)
  rwa [Nat.add_assoc,Nat.mod_add_div,x,y] at b

/-- A few one-sided implications suffice. This is an outer bound,
so no occupancy of a dominated point is inferred from the boundary. -/
def Limits (x y : Int) :=
  y ≤ 307 ∧ (y ≤ 248 ∨ -90 ≤ x) ∧ (y ≤ 249 ∨ -88 ≤ x) ∧
  (y ≤ 251 ∨ -80 ≤ x) ∧ (y ≤ 275 ∨ -66 ≤ x) ∧
  (y ≤ 283 ∨ -61 ≤ x) ∧ (y ≤ 284 ∨ -50 ≤ x)

instance (x y : Int) : Decidable (Limits x y) := by unfold Limits;infer_instance

theorem dominates : ∀ v ∈ marks, ∀ x y, axis.X v ≤ x → y ≤ axis.Y v → Limits x y := by
  have check : (marks.all fun v => decide (Limits (axis.X v) (axis.Y v))) = true := by decide
  intro v mem x y a b
  have h := of_decide_eq_true (List.all_eq_true.mp check v mem)
  unfold Limits at *
  omega

theorem X (z : Cell) : axis.X z = z.1 := by change z.1 * 1 = _; simp
theorem Y (z : Cell) : axis.Y z = z.2 := by change z.2 * 1 = _; simp

def Region (H L : Int) (m : Nat) (z : Cell) :=
  ∃ j : Nat, z.1 ≤ H+((m-1 : Nat) : Int)*2+j*(m*2 : Int) ∧ L+j*(m*2 : Int) ≤ z.2 ∧
    (Limits z.1 z.2 ∨ Limits (z.1+m*2) (z.2+m*2))

theorem bound (c : ArrivalWithMarks T) (h : Direct i)
    (all : Common T i z) (mem : m ∈ live i) : Region (highAt i) (lowAt i) m z := by
  have lo : 256 ≤ i := by unfold Direct at h;omega
  have e := (solver c).tail.envelope (solver c).boundary (S:=T+i) (by omega) (by omega)
    ((listed _ _).mp mem).1 (sides c h) Limits dominates (all _ mem)
  rw [X,Y] at e
  exact e

/-- The two strips in which a shared earlier site can lie. -/
def West (i : Nat) (z : Cell) :=
  -96 ≤ z.1 ∧ z.1 ≤ highAt i + 28 ∧ lowAt i ≤ z.2 ∧ z.2 ≤ 251
def East (i : Nat) (z : Cell) :=
  -66 ≤ z.1 ∧ z.1 ≤ highAt i + 58 ∧ lowAt i + 32 ≤ z.2 ∧ z.2 ≤ 283

theorem hBounds (h : Window i) : -124 ≤ highAt i ∧ highAt i ≤ -123 := by
  unfold Window at h;unfold highAt;repeat first | omega | split

theorem lBounds (h : Window i) : 250 ≤ lowAt i ∧ lowAt i ≤ 251 := by
  unfold Window at h;unfold lowAt;repeat first | omega | split

theorem strips (c : ArrivalWithMarks T) (h : Window i) (all : Common T i z) :
    West i z ∨ East i z := by
  have r : Direct i := by unfold Window at h;unfold Direct;omega
  obtain ⟨a,ax,ay,ab⟩ := bound c r all (m:=15) (by rw [pair h];decide)
  obtain ⟨b,bx,by',bb⟩ := bound c r all (m:=16) (by rw [pair h];decide)
  have hx := hBounds h
  have ly := lBounds h
  unfold Limits at ab bb
  unfold West East
  omega

end AtlasFrontier.LastFailure.Lost260
