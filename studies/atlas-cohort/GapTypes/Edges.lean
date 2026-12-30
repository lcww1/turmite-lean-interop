import GapTypes.Diagonal

/-! Compute the oriented right and bottom edges at a later start and
for any positive multiple of the observation period. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
variable {a : Diagonal} {w : Word} {T p m : Nat} {B : Panel} {H L : Int}

structure Edges (a : Diagonal) (w : Word) (T p : Nat) (H L : Int) : Prop where
  bounds : ∀ i, i < p →
    a.X (orbit w (T+i)).cell ≤ H ∧ L ≤ a.Y (orbit w (T+i)).cell
  right : ∃ i, i < p ∧ a.X (orbit w (T+i)).cell = H
  floor : ∃ i, i < p ∧ a.Y (orbit w (T+i)).cell = L

theorem edges (hp : 0 < p) (h : Hull w T p B) :
    a.Edges w T p (a.high B) (a.low B) :=
  ⟨fun i hi => a.bound (h.cover i hi),a.peakX hp h,a.troughY hp h⟩

theorem Edges.later (e : a.Edges w T p H L) (tr : Translation.Events w a.d p T) (k : Nat) :
    a.Edges w (T+p*k) p (H+k*a.u) (L+k*a.u) := by
  have f (i : Nat) : (orbit w (T+p*k+i)).cell = shift a.d k (orbit w (T+i)).cell := by
    rw [Nat.add_right_comm]
    exact congrArg Reading.cell (repeat_observe tr (T+i) (by omega) k)
  constructor
  · intro i hi
    rw [f,dx,dy]
    have := e.bounds i hi
    omega
  · obtain ⟨i,hi,h⟩ := e.right
    exact ⟨i,hi,by rw [f,dx,h]⟩
  · obtain ⟨i,hi,h⟩ := e.floor
    exact ⟨i,hi,by rw [f,dy,h]⟩

theorem Edges.multiple (e : a.Edges w T p H L) (tr : Translation.Events w a.d p T)
    (pos : 0 < a.u) (hp : 0 < p) (hm : 0 < m) :
    a.Edges w T (p*m) (H+((m-1:Nat):Int)*a.u) L := by
  constructor
  · intro i hi
    have ij := Nat.mod_add_div i p
    have small : i/p < m := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm] at hi)
    have bounds := (e.later tr (i/p)).bounds (i%p) (Nat.mod_lt _ hp)
    rw [Nat.add_assoc,Nat.add_comm (p*(i/p)),ij] at bounds
    have le := Int.mul_le_mul_of_nonneg_right
      (show (↑(i/p:Nat):Int) ≤ (↑(m-1:Nat):Int) by omega) (Int.le_of_lt pos)
    have nonneg := Int.mul_nonneg (Int.natCast_nonneg (i/p)) (Int.le_of_lt pos)
    omega
  · obtain ⟨j,hj,h⟩ := (e.later tr (m-1)).right
    refine ⟨p*(m-1)+j,?_,by rw [← Nat.add_assoc]; exact h⟩
    have eq : p*m = p*(m-1)+p := by rw [← Nat.mul_succ,show (m-1).succ=m by omega]
    omega
  · obtain ⟨j,hj,h⟩ := e.floor
    exact ⟨j,Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_right _ hm),h⟩

/-- A mark in the unread half-plane reaches a copy of the rectangle.
j is the copy index and m is the multiplier. -/
def Reached (a : Diagonal) (H L : Int) (m : Nat) (z : Cell) : Prop :=
  ∃ j : Nat, a.X z ≤ H+j*(m*a.u) ∧ L+j*(m*a.u) ≤ a.Y z

/-- One signed floor division is enough. -/
def reaches (a : Diagonal) (H L : Int) (m : Nat) (z : Cell) : Bool :=
  let stride := m*a.u
  let j := (a.Y z-L)/stride
  decide (0 ≤ j ∧ a.X z ≤ H+j*stride)

theorem reaches_iff (pos : 0 < a.u) (hm : 0 < m) (z : Cell) :
    a.reaches H L m z = true ↔ a.Reached H L m z := by
  have stride : 0 < (m:Int)*a.u := Int.mul_pos (by omega) pos
  simp only [reaches,decide_eq_true_eq,Reached]
  let j := (a.Y z-L)/((m:Int)*a.u)
  have ends : j*((m:Int)*a.u) ≤ a.Y z-L :=
    (Int.le_ediv_iff_mul_le stride).mp (Int.le_refl j)
  change 0 ≤ j ∧ a.X z ≤ H+j*(m*a.u) ↔ _
  constructor
  · rintro ⟨nonneg,x⟩
    refine ⟨j.toNat,?_⟩
    rw [Int.toNat_of_nonneg nonneg]
    omega
  · rintro ⟨i,x,y⟩
    have le : (i:Int) ≤ j := (Int.le_ediv_iff_mul_le stride).mpr (by omega)
    have := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt stride)
    omega

/-- A reached unread mark must belong to the sweep of any successful
rectangle for this lag, even when the proposed rectangle is not tight. -/
theorem Edges.forced {V : Panel} {z : Cell} (e : a.Edges w T p H L)
    (r : Rectangle w T p (scale a.d m) V)
    (active : ∀ t, T ≤ t → ¬ a.idle (orbit w t).cell)
    (off : a.idle z) (touch : a.Reached H L m z) : Sweep V (scale a.d m) z := by
  obtain ⟨j,hx,hy⟩ := touch
  obtain ⟨i,hi,h⟩ := e.right
  obtain ⟨n,hn,y⟩ := e.floor
  let v := back a.d (j*m) z
  have eq : shift a.d (j*m) v = z := shift_back _ _ _
  have idle : a.idle v := (a.line _ _).mp (by rwa [eq])
  have x1 := a.dx (j*m) v
  have y1 := a.dy (j*m) v
  rw [eq,Int.natCast_mul,Int.mul_assoc] at x1 y1
  exact ⟨v,j,a.between (r.inside i hi) (r.inside n hn)
    (active _ (by omega)) (active _ (by omega)) idle (by omega) (by omega),
    by rw [scaled,eq]⟩

theorem Edges.encloses {V : Panel} {z : Cell} (e : a.Edges w T p H L)
    (pos : 0 < a.u) (h : Hull w T p V)
    (active : ∀ t, T ≤ t → a.Q (orbit w t).cell)
    (mem : Sweep V (scale a.d m) z) :
    a.Q z ∧ a.Reached H L m z := by
  obtain ⟨v,j,hv,rfl⟩ := mem
  obtain ⟨lo,hi,q⟩ := h.minimal _ (a.closed L H)
    (fun i h => ⟨(e.bounds i h).2,(e.bounds i h).1,active _ (by omega)⟩) v hv
  rw [scaled]
  refine ⟨a.forward pos q _,j,?_⟩
  rw [dx,dy,Int.natCast_mul,Int.mul_assoc]
  omega

end AtlasFrontier.LastFailure.Diagonal
