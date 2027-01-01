import Five.Literal

/-! Count all disagreements, keeping physical coordinates and copy indices.
Only one of the fifteen geometries has any in the second copy. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
open LastFailure.Diagonal TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def firstSize (x : Int) (m : Nat) : Nat :=
  match m with
  | 3 => if x = -72 then 1 else 2
  | 4 => if x = -70 then 26 else if x = -71 then 21 else 15
  | 5 => if x = -70 then 39 else if x = -71 then 29 else 18
  | 6 => if x = -70 then 49 else if x = -71 then 34 else 18
  | _ => if x = -70 then 52 else if x = -71 then 35 else 18

def second (x : Int) (m : Nat) : List Cell :=
  if x = -70 ∧ m = 6 then [(-112,14),(-112,15)] else []

def correct (x : Int) (m : Nat) :=
  decide ((clashes x m 0).length = firstSize x m ∧ clashes x m 1 = second x m)

theorem census : ([-70,-71,-72].all fun x =>
    [3,4,5,6,7].all (correct x)) = true := by
  decide +kernel

theorem numbers (i : Nat) {m : Nat} (hm : m ∈ [3,4,5,6,7]) :
    (clashes (east i) m 0).length = firstSize (east i) m ∧
    clashes (east i) m 1 = second (east i) m :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp census _ (columns i)) _ hm)

private theorem blank_past {i m j : Nat} (hm : 4 ≤ m) (hj : 2 ≤ j)
    {u : Cell} (h : u ∈ region (east i) m) : readAt m j u = 0 := by
  have hx : u.1 ≤ east i := (of_decide_eq_true (List.mem_filter.mp h).2 :
    u.1 ≤ east i ∧ 74-5*(m:Int) ≤ u.2 ∧ 7*u.2 - 5*u.1 < 873).1
  have bound : east i ≤ -70 := by unfold east;split <;> (try split) <;> decide
  have big : 8 ≤ j*m := Nat.mul_le_mul hj hm
  unfold readAt
  rw [axis.scaled]
  apply ite_eq_right
  intro mem
  have low : -122 ≤ u.1 + ((j*m : Nat):Int)*(-7) := mem.1
  omega

theorem empty_later {i m j : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (hm : m ∈ [3,4,5,6,7]) (hj : 2 ≤ j) : clashes (east i) m j = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z mem
  by_cases h : m = 3
  · subst m
    obtain ⟨l,r,c⟩ := (enumerates lo hi hm j z).mp mem
    have := ((smaller lo hi j z l r).mp c).1
    omega
  have big : 4 ≤ m := by simp at hm;omega
  obtain ⟨u,hit,_⟩ := List.mem_map.mp mem
  obtain ⟨inside,ne⟩ := List.mem_filter.mp hit
  have eq := (blank_past big hj inside).trans (blank_past big (by omega : 2 ≤ j+1) inside).symm
  exact (bne_iff_ne.mp ne) eq

/-- Number of distinct failing cells in copy j of the m-period box.
Use enumerates and unique_clashes for the exact bijection. -/
def number (i m j : Nat) :=
  if j = 0 then firstSize (east i) m else if j = 1 then (second (east i) m).length else 0

theorem sizes {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (hm : m ∈ [3,4,5,6,7]) (j : Nat) : (clashes (east i) m j).length = number i m j := by
  match j with
  | 0 => exact (numbers i hm).1
  | 1 => exact congrArg List.length (numbers i hm).2
  | j+2 => rw [empty_later lo hi hm (by omega)];rfl

def total (j : Nat) := ((List.range 32).map fun k =>
  ([3,4,5,6,7].map fun m => number (3016+k) m j).sum).sum

theorem volume : total 0 = 4302 ∧ total 1 = 40 ∧ total 0 + total 1 = 4342 := by
  decide +kernel

end AtlasFrontier.Five
