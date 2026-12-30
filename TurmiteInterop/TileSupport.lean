module

public import TurmiteInterop.SparseReplay

/-!
# Exact support of sparse tile boards

The support enumerates tile keys with a nonzero packed value. A branch
whose own value is zero may still contain occupied descendants. The
results hold on arbitrary boards, including unpruned ones.

These are counts of packed tiles. They do not count nonzero cells or
sites visited earlier in a trajectory.
-/
@[expose] public section
namespace TurmiteInterop.SparseReplay.Board
set_option autoImplicit false

/-- Enumerate keys in trie order, lifting child keys to the odd and
positive even keys respectively. -/
def support : Board → List Nat
  | .empty => []
  | .node v l r =>
    (if v == 0 then [] else [0]) ++
      ((support l).map (fun i => 2*i+1) ++ (support r).map (fun i => 2*i+2))

/-- Count nonzero packed values without allocating the list of keys. -/
def occupied : Board → Nat
  | .empty => 0
  | .node v l r => (if v == 0 then 0 else 1) + occupied l + occupied r

private theorem route_eq (n m i : Nat) (hn : i ≤ n) (hm : i ≤ m) :
    route n i = route m i := by
  induction n generalizing m i with
  | zero =>
    rw [show i = 0 by omega]
    cases m <;> rfl
  | succ n ih =>
    cases i with
    | zero => cases m <;> rfl
    | succ i =>
      cases m with
      | zero => omega
      | succ m => rw [route,route,ih m (i/2) (by omega) (by omega)]

private theorem lookup_odd (v : Nat) (l r : Board) (i : Nat) :
    (node v l r).lookup (2*i+1) = l.lookup i := by
  unfold lookup address
  rw [route,show 2*i / 2 = i by omega,route_eq (2*i) i i (by omega) (by omega)]
  simp [get,child]

private theorem lookup_even (v : Nat) (l r : Board) (i : Nat) :
    (node v l r).lookup (2*i+2) = r.lookup i := by
  unfold lookup address
  rw [route,show (2*i+1) / 2 = i by omega,route_eq (2*i+1) i i (by omega) (by omega)]
  simp [get,child,show (2*i+1) % 2 = 1 by omega]

private theorem node_membership (v : Nat) (l r : Board) (k : Nat) :
    k ∈ (node v l r).support ↔
      (k = 0 ∧ v ≠ 0) ∨
      (∃ i ∈ l.support, 2*i+1 = k) ∨ (∃ i ∈ r.support, 2*i+2 = k) := by
  by_cases h : v = 0 <;> simp [support,List.mem_map,h]

/-- The enumerated keys are exactly the nonzero lookups. -/
theorem mem_support (b : Board) (i : Nat) : i ∈ b.support ↔ b.lookup i ≠ 0 := by
  induction b generalizing i with
  | empty => simp [support]
  | node v l r ihl ihr =>
    have key : i = 0 ∨ ∃ k, i = 2*k+1 ∨ i = 2*k+2 := by
      by_cases h : i = 0
      · exact Or.inl h
      · exact Or.inr ⟨(i-1)/2,by omega⟩
    rw [node_membership]
    rcases key with rfl | ⟨k,rfl | rfl⟩
    · simp [show (node v l r).lookup 0 = v by rfl]
    · rw [lookup_odd,← ihl]
      constructor
      · rintro (⟨h,_⟩ | ⟨j,h,e⟩ | ⟨j,_,e⟩)
        · omega
        · rwa [show k = j by omega]
        · omega
      · exact fun h => Or.inr (Or.inl ⟨k,h,rfl⟩)
    · rw [lookup_even,← ihr]
      constructor
      · rintro (⟨h,_⟩ | ⟨j,_,e⟩ | ⟨j,h,e⟩)
        · omega
        · omega
        · rwa [show k = j by omega]
      · exact fun h => Or.inr (Or.inr ⟨k,h,rfl⟩)

/-- Each occupied key is counted once. -/
theorem nodup_support (b : Board) : b.support.Nodup := by
  induction b with
  | empty => simp [support]
  | node v l r ihl ihr =>
    rw [support,List.nodup_append,List.nodup_append]
    refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
    · split <;> simp
    · apply List.pairwise_map.mpr
      exact ihl.imp (by intro i j ne; omega)
    · apply List.pairwise_map.mpr
      exact ihr.imp (by intro i j ne; omega)
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      omega
    · intro x hx y hy
      have eq : x = 0 := by split at hx <;> simp_all
      rcases List.mem_append.mp hy with h | h
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        omega

theorem length_support (b : Board) : b.support.length = b.occupied := by
  induction b with
  | empty => rfl
  | node v l r ihl ihr =>
    by_cases h : v = 0 <;> simp [support,occupied,ihl,ihr,h] <;> omega

end TurmiteInterop.SparseReplay.Board
