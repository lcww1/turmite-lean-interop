import GapTypes.Single

/-! If the next comparison can fail as well, both ends of a stationary
pair matter. A nonzero symbol in copy j+1 can face a zero in copy j. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

theorem Tail.partners {a : Diagonal} {w : Word} {T E S p m j l r : Nat} {z : Cell}
    (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) :
    Clash w S (p*m) (scale a.d m) j z l r ↔
      (a.Blocker w S p m j z ∨ a.Blocker w S p m (1+j) (shift (scale a.d m) 1 z)) ∧
      (orbit w T).symbols z = l ∧
      (orbit w T).symbols (shift (scale a.d m) 1 z) = r ∧ l ≠ r := by
  have next : a.idle (shift (scale a.d m) 1 z) ↔ a.idle z := by rw [scaled,line]
  constructor
  · rintro ⟨mem,rfl,rfl,bad⟩
    have off : a.idle z := by
      apply Classical.byContradiction
      intro active
      obtain ⟨A,h,x,hx,rfl⟩ := mem
      have e := edges (a:=a) (Nat.mul_pos c.positive hm) h
      have loc := (e.encloses (m:=m) c.pos h (fun t ht => c.inside _ (by omega))
        ⟨x,j,hx,rfl⟩).1
      apply bad
      rw [a.scaled m 1,Nat.one_mul,c.active_match lo loc active m]
    have off' := next.mpr off
    refine ⟨?_,(c.unchanged off lo).symm,(c.unchanged off' (by omega)).symm,bad⟩
    by_cases ink : (orbit w S).symbols z = 0
    · right
      obtain ⟨A,h,x,hx,rfl⟩ := mem
      refine ⟨off',?_,A,h,x,hx,(add_shift _ _ _ _).symm⟩
      rw [c.unchanged off' (by omega),← c.unchanged off' (show T ≤ S+p*m by omega)]
      exact fun clear => bad (ink.trans clear.symm)
    exact Or.inl ⟨off,ink,mem⟩
  rintro ⟨mark,rfl,rfl,bad⟩
  have off : a.idle z := mark.elim (fun h => h.1) (fun h => next.mp h.1)
  refine ⟨?_,c.unchanged off lo,c.unchanged (next.mpr off) (by omega),bad⟩
  rcases mark with h|⟨_,_,A,h,x,hx,eq⟩
  · exact h.2.2
  rw [← add_shift] at eq
  exact ⟨A,h,x,hx,by simpa using congrArg (back (scale a.d m) 1) eq⟩

end AtlasFrontier.LastFailure.Diagonal
