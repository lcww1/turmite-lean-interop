import GapTypes.Power

/-! Where a verdict can change on a translating path. A one-step
slide adds at most one physical column at the high end of X and
removes at most one physical row at the low end of Y. The only new
obstruction is on that column, possibly in a later translated copy. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T E S p m : Nat} {M : List Cell}
  {H L H' L' : Int}

private theorem unit (a : Diagonal) (w : Word) (t : Nat) :
    a.rawX (orbit w (t+1)).cell ≤ a.rawX (orbit w t).cell + 1 ∧
    a.rawY (orbit w (t+1)).cell ≤ a.rawY (orbit w t).cell + 1 := by
  have stepBound (z : Cell) (h : Side) :
      (neighbour z h).1 ≤ z.1+1 ∧ z.1 ≤ (neighbour z h).1+1 ∧
      (neighbour z h).2 ≤ z.2+1 ∧ z.2 ≤ (neighbour z h).2+1 := by
    cases h <;> simp [neighbour] <;> omega
  have h := stepBound (orbit w t).cell (orbit w (t+1)).heading
  have eq : neighbour (orbit w t).cell (orbit w (t+1)).heading = (orbit w (t+1)).cell := by
    rw [orbit];rfl
  rw [eq] at h
  unfold rawX rawY
  repeat' first | split | omega

/-- Both signed extremes are nondecreasing, even at an unequal drift.
The discarded departure reappears at the end, further along both axes. -/
theorem Tail.monotone (c : a.Tail w T E p) (lo : T ≤ S) (hm : 0 < m)
    (e : a.Edges w S (p*m) H L) (f : a.Edges w (S+1) (p*m) H' L') :
    H ≤ H' ∧ L ≤ L' := by
  have hp := Nat.mul_pos c.positive hm
  have tr : (orbit w (S+p*m)).cell = shift a.d m (orbit w S).cell :=
    congrArg Reading.cell (repeat_observe c.tr S lo m)
  have last := f.bounds (p*m-1) (by omega)
  rw [show S+1+(p*m-1)=S+p*m by omega,tr,dx,dy] at last
  have first := e.bounds 0 hp
  have moved := Int.mul_pos (show 0 < (m:Int) by omega) c.pos
  constructor
  · obtain ⟨i,hi,eq⟩ := e.right
    cases i with
    | zero => simp only [Nat.add_zero] at eq;omega
    | succ i =>
      have h := f.bounds i (by omega)
      rw [show S+1+i=S+i.succ by omega] at h
      rw [← eq];exact h.1
  obtain ⟨i,hi,eq⟩ := f.floor
  by_cases small : i+1 < p*m
  · have h := e.bounds (i+1) small
    rw [show S+(i+1)=S+1+i by omega] at h
    omega
  rw [show S+1+i=S+p*m by omega,tr,dy] at eq
  simp only [Nat.add_zero] at first
  omega

/-- In every translated copy, a site crossed by a single-step edge
has the new high coordinate (or the old low coordinate). Work in
physical cells so the weighted map need not be onto. -/
private theorem cross (c : a.Tail w T E p) (lo : T ≤ S)
    (e : a.Edges w S (p*m) H L) (f : a.Edges w (S+1) (p*m) H' L')
    (z : Cell) (j : Nat) :
    (H+j*(m*a.u) < a.X z → a.X z ≤ H'+j*(m*a.u) → a.X z = H'+j*(m*a.u)) ∧
    (L+j*(m*a.u) ≤ a.Y z → a.Y z < L'+j*(m*a.u) → a.Y z = L+j*(m*a.u)) := by
  have tr (i : Nat) : (orbit w (S+i+p*(j*m))).cell = shift a.d (j*m) (orbit w (S+i)).cell :=
    congrArg Reading.cell (repeat_observe c.tr _ (by omega) (j*m))
  have stepAt (i : Nat) := unit a w (S+i+p*(j*m))
  constructor
  · intro past here
    obtain ⟨i,hi,eq⟩ := f.right
    have old := e.bounds i hi
    have h := stepAt i
    rw [show S+i+p*(j*m)+1=S+(i+1)+p*(j*m) by omega,tr,tr,
      show S+(i+1)=S+1+i by omega] at h
    have before : a.X (shift a.d (j*m) (orbit w (S+i)).cell) < a.X z := by
      rw [dx,Int.natCast_mul,Int.mul_assoc];omega
    have bound : a.X (shift a.d (j*m) (orbit w (S+1+i)).cell) ≤ a.X z := by
      rw [X,X,Int.mul_le_mul_right a.wx_pos]
      rw [X,X,Int.mul_lt_mul_right a.wx_pos] at before
      omega
    rw [dx,eq,Int.natCast_mul,Int.mul_assoc] at bound
    omega
  intro here past
  obtain ⟨i,hi,eq⟩ := e.floor
  have next := f.bounds i hi
  have h := stepAt i
  rw [show S+i+p*(j*m)+1=S+(i+1)+p*(j*m) by omega,tr,tr,
    show S+(i+1)=S+1+i by omega] at h
  have after : a.Y z < a.Y (shift a.d (j*m) (orbit w (S+1+i)).cell) := by
    rw [dy,Int.natCast_mul,Int.mul_assoc];omega
  have bound : a.Y z ≤ a.Y (shift a.d (j*m) (orbit w (S+i)).cell) := by
    rw [Y,Y,Int.mul_le_mul_right a.wy_pos]
    rw [Y,Y,Int.mul_lt_mul_right a.wy_pos] at after
    omega
  rw [dy,eq,Int.natCast_mul,Int.mul_assoc] at bound
  omega

/-- After a pass, failure is equivalent to a listed mark on a newly
exposed high edge. The other coordinate need only clear the low edge. -/
theorem Tail.loss_iff (c : a.Tail w T E p) (boundary : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (e : a.Edges w S (p*m) H L) (f : a.Edges w (S+1) (p*m) H' L')
    (pass : Good w S (p*m) (scale a.d m)) :
    ¬ Good w (S+1) (p*m) (scale a.d m) ↔
      H < H' ∧ ∃ z ∈ M, ∃ j : Nat, a.X z = H'+j*(m*a.u) ∧ L'+j*(m*a.u) ≤ a.Y z := by
  rw [c.powered boundary lo late hm e] at pass
  rw [c.powered boundary (by omega) (by omega) hm f,Classical.not_not]
  constructor
  · rintro ⟨z,mem,j,x,y⟩
    have low := (c.monotone lo hm e f).2
    have past : H+j*(m*a.u) < a.X z := by
      apply Int.lt_of_not_ge
      exact fun le => pass ⟨z,mem,j,le,by omega⟩
    exact ⟨by omega,z,mem,j,(cross c lo e f z j).1 past x,y⟩
  rintro ⟨_,z,mem,j,x,y⟩
  exact ⟨z,mem,j,Int.le_of_eq x,y⟩

/-- If the next start succeeds, the preceding start fails exactly
when a listed mark lies on a departing low edge. -/
theorem Tail.recovery_iff (c : a.Tail w T E p) (boundary : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (e : a.Edges w S (p*m) H L) (f : a.Edges w (S+1) (p*m) H' L')
    (pass : Good w (S+1) (p*m) (scale a.d m)) :
    ¬ Good w S (p*m) (scale a.d m) ↔
      L < L' ∧ ∃ z ∈ M, ∃ j : Nat, a.X z ≤ H+j*(m*a.u) ∧ a.Y z = L+j*(m*a.u) := by
  rw [c.powered boundary (by omega) (by omega) hm f] at pass
  rw [c.powered boundary lo late hm e,Classical.not_not]
  constructor
  · rintro ⟨z,mem,j,x,y⟩
    have high := (c.monotone lo hm e f).1
    have past : a.Y z < L'+j*(m*a.u) := by
      apply Int.lt_of_not_ge
      exact fun le => pass ⟨z,mem,j,by omega,le⟩
    exact ⟨by omega,z,mem,j,x,(cross c lo e f z j).2 y past⟩
  rintro ⟨_,z,mem,j,x,y⟩
  exact ⟨z,mem,j,x,Int.le_of_eq y.symm⟩

end AtlasFrontier.LastFailure.Diagonal
