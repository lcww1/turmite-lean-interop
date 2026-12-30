import Opposite.SwitchCorners

/-! Rectangular patches of physical mismatches on the switching word.
All counts concern starts after a first pass for the indicated lag. -/
namespace AtlasFrontier.LastFailure.Switch
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
attribute [local irreducible] orbit

def patch (r : Contact) : Panel :=
  if r.m = 1 then ⟨542,302,(r.cell.1-541).toNat,1⟩
  else ⟨r.cell.1,r.cell.2,(543-r.cell.1).toNat,(287-r.cell.2).toNat⟩

def contacts := ne ++ sw

private theorem filled {r : Contact} (mem : r ∈ contacts) {z : Cell}
    (inside : (patch r).Inside z) :
    band.frame.Inside z ∧ (band.expand start).symbols z ≠ 0 := by
  have check : ∀ row ∈ contacts, ∀ x ∈ (patch row).cells,
      band.frame.Inside x ∧ (band.expand start).symbols x ≠ 0 := by decide +kernel
  exact check r mem z ((patch r).covers inside)

theorem exact_patch {T m i : Nat} (hit : Entrance T)
    {r : Contact} (mem : r ∈ contacts) (h : r.Covers m i) (j : Nat) (z : Cell) (l n : Nat) :
    Clash band.word (T+i) (124*m) (scale (2,-2) m) j z l n ↔
      j = 0 ∧ n = 0 ∧ (patch r).Inside z ∧ (band.expand start).symbols z = l := by
  have props : ∀ u ∈ contacts,
      if u.m = 1 then u.cell.2 = 302 ∧ 542 ≤ u.cell.1 ∧ u.cell.1 ≤ 543
      else 539 ≤ u.cell.1 ∧ u.cell.1 ≤ 542 ∧ 283 ≤ u.cell.2 ∧ u.cell.2 ≤ 286 := by
    decide +kernel
  have bounds' := props r mem
  obtain hn|hs := List.mem_append.mp mem
  · have one : r.m = 1 := by simp [ne] at hn; rcases hn with rfl|rfl <;> rfl
    rw [ite_eq_left one] at bounds'
    rw [(northeast hit hn h).2.2]
    simp only [patch,ite_eq_left one,Panel.Inside,upper,Diagonal.Q,Diagonal.X,Diagonal.Y,
      Diagonal.rawX,Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,
      Diagonal.idle,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_true,ite_false]
    constructor
    · rintro ⟨rfl,rfl,ink,rfl,hh⟩
      have := bounds hit (z:=z) (by omega) ink
      have near : band.frame.Inside z := by simp only [band,Panel.Inside]; omega
      exact ⟨rfl,rfl,by omega,(field hit _ (Or.inl near)).symm⟩
    rintro ⟨rfl,rfl,hz,rfl⟩
    obtain ⟨inside,ink⟩ := filled mem (z:=z) (by simp only [patch,ite_eq_left one,Panel.Inside];exact hz)
    exact ⟨rfl,rfl,ink,field hit _ (Or.inl inside),by omega⟩
  · have win := (coverage m i).2.mp ⟨r,hs,h⟩
    have one : r.m ≠ 1 := by have := h.1;omega
    rw [ite_eq_right one] at bounds'
    rw [(southwest hit hs h).2.2]
    simp only [patch,ite_eq_right one,Panel.Inside,lower,Diagonal.Q,Diagonal.X,Diagonal.Y,
      Diagonal.rawX,Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,
      Diagonal.idle,Int.mul_one,Int.natCast_zero,Int.zero_add,Bool.false_eq_true,ite_true,ite_false]
    constructor
    · rintro ⟨rfl,rfl,ink,rfl,hh⟩
      have := bounds hit (z:=z) (by omega) ink
      have near : band.frame.Inside z := by simp only [band,Panel.Inside]; omega
      exact ⟨rfl,rfl,by omega,(field hit _ (Or.inl near)).symm⟩
    rintro ⟨rfl,rfl,hz,rfl⟩
    obtain ⟨inside,ink⟩ := filled mem (z:=z) (by simp only [patch,ite_eq_right one,Panel.Inside];exact hz)
    exact ⟨rfl,rfl,ink,field hit _ (Or.inl inside),by omega⟩

/-- Disjoint time intervals at each multiplier make it valid to add
length times area, even when two multipliers fail at the same start. -/
def totals (rows : List Contact) : Nat × Nat :=
  ((rows.map fun r => r.stop-r.lo).sum,
    (rows.map fun r => (r.stop-r.lo)*(patch r).width*(patch r).height).sum)

theorem census :
    contacts.Pairwise (fun a b => a.m < b.m ∨ a.m = b.m ∧ a.stop ≤ b.lo) ∧
    (∀ r ∈ contacts, r.lo < r.stop ∧ 0 < (patch r).width ∧ 0 < (patch r).height) ∧
    totals ne = (114,198) ∧ totals sw = (292,1296) ∧ totals contacts = (406,1494) := by
  decide +kernel

end AtlasFrontier.LastFailure.Switch
