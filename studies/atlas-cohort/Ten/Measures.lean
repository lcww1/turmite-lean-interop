import Ten.Regions
import Ten.Count

/-! Intersection is taken in physical coordinates. The two compared
symbols and the copy index need not agree across multipliers. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def sites (c : Cell) (m : Nat) : List Cell := (pairs c m).map Prod.snd

def intersect (xs : List (List Cell)) : List Cell :=
  match xs with
  | [] => []
  | ys :: rest => ys.filter fun z => rest.all (fun v => v.contains z)

theorem intersect_iff {xs : List (List Cell)} (h : xs ≠ []) (z : Cell) :
    z ∈ intersect xs ↔ ∀ ys ∈ xs, z ∈ ys := by
  cases xs with
  | nil => contradiction
  | cons head tail => simp [intersect,List.all_eq_true]

theorem separation (i : Nat) : (box i).2 - (box i).1 ≤ -188 := by
  simp only [box,column,height]
  split <;> split <;> (try split) <;> omega

/-- On this tail, a physical site cannot clash in two copies of the
same multiplier at the same start. -/
theorem distinct_sites (i m : Nat) : (sites (box i) m).Nodup := by
  have ordered {j k : Nat} {z : Cell} (lt : j < k)
      (a : (j,z) ∈ pairs (box i) m) (b : (k,z) ∈ pairs (box i) m) : False := by
    by_cases hm : 0 < m
    · have bounds (n : Nat) (h : (n,z) ∈ pairs (box i) m) :=
        (mem_triangle _ _ _).mp (List.mem_filter.mp ((mem_pairs hm z).mp h)).1
      have hj := bounds _ a
      have hk := bounds _ b
      unfold top at hj hk
      have step : j*m + m ≤ k*m := by
        rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ lt
      have := separation i
      omega
    have zero : m = 0 := by omega
    simp only [pairs,zero,Nat.div_zero,List.mem_flatMap,List.mem_map,List.mem_range,
      Prod.mk.injEq] at a b
    obtain ⟨_,_,_,_,rfl,_⟩ := a
    obtain ⟨_,_,_,_,rfl,_⟩ := b
    omega
  unfold sites List.Nodup
  rw [List.pairwise_map]
  apply (unique_pairs _ _).imp_of_mem
  intro ⟨j,x⟩ ⟨k,y⟩ a b ne eq
  change x = y at eq
  subst y
  rcases Nat.lt_trichotomy j k with lt|e|gt
  · exact ordered lt a b
  · exact ne (by rw [e])
  · exact ordered gt b a

def shared (c : Cell) (ms : List Nat) := intersect (ms.map (sites c))

structure Counts where
  sizes : List Nat
  copies : List Nat
  common : List Cell
  deriving DecidableEq, Repr

def measure (c : Cell) (ms : List Nat) : Counts :=
  let ps := ms.map (pairs c)
  ⟨ps.map List.length, [0,1,2].map (fun j => (ps.flatten.filter (·.1 == j)).length),
    shared c ms⟩

end AtlasFrontier.Ten
