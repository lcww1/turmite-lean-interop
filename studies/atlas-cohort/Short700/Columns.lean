import TurmiteInterop.GroupedVisits

/-! Certify equality of multisets in strips of columns. The two outer
strips include all cells beyond the boundary, so an unexpected coordinate
cannot disappear from the check. The cut points need not be attainable. -/
namespace AtlasFrontier.Short700.Columns
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

variable {xs ys : List Cell} {l m r : Int}

/-- A column slice, with the outside columns folded into the edge slices. -/
def slice (width : Int) (lo hi : Int) (zs : List Cell) :=
  zs.filter fun z => decide (lo ≤ max 0 (min (width-1) z.1) ∧ max 0 (min (width-1) z.1) < hi)

def Same (width : Int) (xs ys : List Cell) (lo hi : Int) :=
  (slice width lo hi xs).Perm (slice width lo hi ys)

variable {width : Int}

theorem check {depth : Nat}
    (ok : (Grouped.sort depth (slice width l r ys) == slice width l r xs) = true) :
    Same width xs ys l r := by
  unfold Same
  rw [← eq_of_beq ok]
  exact Grouped.sort_perm _ _

theorem split (a : Same width xs ys l m) (b : Same width xs ys m r)
    (lo : l ≤ m) (hi : m ≤ r) : Same width xs ys l r := by
  let left := fun z : Cell => decide (max 0 (min (width-1) z.1) < m)
  have partition (zs) : (slice width l m zs ++ slice width m r zs).Perm (slice width l r zs) := by
    have h := List.filter_append_perm left (slice width l r zs)
    unfold slice at *
    rw [List.filter_filter,List.filter_filter] at h
    have eqL : (fun z : Cell => left z &&
        decide (l ≤ max 0 (min (width-1) z.1) ∧ max 0 (min (width-1) z.1) < r)) =
        (fun z : Cell => decide (l ≤ max 0 (min (width-1) z.1) ∧ max 0 (min (width-1) z.1) < m)) := by
      funext z;apply Bool.eq_iff_iff.mpr;simp [left];omega
    have eqR : (fun z : Cell => !left z &&
        decide (l ≤ max 0 (min (width-1) z.1) ∧ max 0 (min (width-1) z.1) < r)) =
        (fun z : Cell => decide (m ≤ max 0 (min (width-1) z.1) ∧ max 0 (min (width-1) z.1) < r)) := by
      funext z;apply Bool.eq_iff_iff.mpr;simp [left];omega
    rw [eqL,eqR] at h
    exact h
  exact (partition xs).symm.trans ((List.Perm.append a b).trans (partition ys))

theorem all (positive : 0 < width) (h : Same width xs ys 0 width) : xs.Perm ys := by
  have eq (zs) : slice width 0 width zs = zs := by
    rw [slice,List.filter_eq_self]
    intro z _
    apply decide_eq_true
    omega
  rwa [Same,eq,eq] at h

end AtlasFrontier.Short700.Columns
