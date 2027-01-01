import GapTypes.Tips
import GapTypes.Partners

/-! The digits along the transverse corner ray give *every* corner
disagreement in every translated copy. No later pass is required. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T E S p m j l r : Nat} {z u : Cell}

/-- In a one-sided tail, record changes between consecutive symbols
on one ray of the entrance board. This also catches 0 to nonzero. -/
theorem Tail.corner_changes (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) (e : a.Edges w S (p*m) (a.X z) (a.Y z)) :
    let v := scale a.d m
    a.Corner w S (p*m) u ∧ Clash w S (p*m) v j (shift v j u) l r ↔
      u = z ∧ a.idle z ∧ (orbit w T).symbols (shift v j z) = l ∧
      (orbit w T).symbols (shift v (j+1) z) = r ∧ l ≠ r := by
  let v := scale a.d m
  have still (n : Nat) (x : Cell) : a.idle (shift v n x) ↔ a.idle x := by
    unfold v; rw [a.scaled,a.line]
  change a.Corner w S (p*m) u ∧ Clash w S (p*m) v j (shift v j u) l r ↔ _
  constructor
  · rintro ⟨⟨first,second⟩,clash⟩
    have digits := (c.partners lo late hm).mp clash
    have off : a.idle u := by
      rcases digits.1 with h|h
      · exact (still j u).mp h.1
      · exact (still j u).mp ((still 1 _).mp h.1)
    obtain ⟨A,h,x,hx,eq⟩ := clash.1
    have eq' : x = u := by simpa using congrArg (back v j) eq
    subst x
    obtain ⟨yl,xh,_⟩ := h.minimal _ (a.closed (a.Y z) (a.X z))
      (fun i hi => ⟨(e.bounds i hi).2,(e.bounds i hi).1,c.inside _ (by omega)⟩) u hx
    obtain ⟨i,hi,top⟩ := e.right
    obtain ⟨k,hk,bottom⟩ := e.floor
    have f := c.never (S+i) (by omega)
    have g := c.never (S+k) (by omega)
    unfold idle at f g off
    have xu : a.X u = a.X z := by
      rcases first with m|m
      · have := m i hi; omega
      · have := m k hk; omega
    have yu : a.Y u = a.Y z := by
      rcases second with m|m
      · have := m i hi; omega
      · have := m k hk; omega
    have eq := coords xu yu
    subst u
    refine ⟨rfl,off,digits.2.1,?_,digits.2.2.2⟩
    rw [Nat.add_comm j,← add_shift]
    exact digits.2.2.1
  rintro ⟨rfl,off,hx,hy,bad⟩
  have corner : a.Corner w S (p*m) u :=
    ⟨.inl fun i hi => (e.bounds i hi).1,.inr fun i hi => (e.bounds i hi).2⟩
  obtain ⟨A,h⟩ := hull_exists w S (Nat.mul_pos c.positive hm)
  obtain ⟨i,hi,top⟩ := e.right
  obtain ⟨k,hk,bottom⟩ := e.floor
  have mem : A.Inside u := a.between (h.cover i hi) (h.cover k hk)
    (c.never _ (by omega)) (c.never _ (by omega)) off (by omega) (by omega)
  refine ⟨corner,⟨A,h,u,mem,rfl⟩,?_,?_,bad⟩
  · exact (c.unchanged ((still j u).mpr off) lo).trans hx
  · rw [add_shift,Nat.add_comm 1]
    exact (c.unchanged ((still _ u).mpr off) (by omega)).trans hy


/-- A literal 1 to 0 comparison at the first copy, by edge bounds.
The field assumptions are evaluated once at the entrance. -/
theorem Tail.one_zero (c : a.Tail w T E p) {M : List Cell}
    (boundary : a.Boundary w T M) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) {H L : Int} (e : a.Edges w S (p*m) H L)
    (off : a.idle z) (ink : (orbit w T).symbols z = 1)
    (clear : (orbit w T).symbols (shift (scale a.d m) 1 z) = 0)
    (q : a.Q z) (x : a.X z ≤ H) (y : L ≤ a.Y z) :
    a.Blocker w S p m 0 z ∧
    Clash w S (p*m) (scale a.d m) 0 z 1 0 ∧ ¬ Good w S (p*m) (scale a.d m) := by
  have hit : a.Blocker w S p m 0 z :=
    (c.blocker_iff lo late hm e).mpr ⟨off,by rw [ink];decide,q,by simpa using x,by simpa using y⟩
  exact ⟨hit,(c.partners lo late hm).mpr ⟨.inl hit,ink,clear,by decide⟩,
    (c.failure_iff boundary lo late hm).mpr ⟨0,z,hit⟩⟩

end AtlasFrontier.LastFailure.Diagonal
