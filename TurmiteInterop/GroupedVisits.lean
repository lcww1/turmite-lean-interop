module

public import TurmiteInterop.VisitCount

/-! Check a visit minimum with one witness count, a sort and a scan.
Soundness needs only the permutation theorem for the sort. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Grouped
set_option autoImplicit false

/-- The current run consists of n copies of x. -/
def runs (m : Nat) (x : Cell) (n : Nat) : List Cell → Bool
  | [] => decide (m ≤ n)
  | y :: ys =>
    if x = y then runs m x (n+1) ys else decide (m ≤ n) && runs m y 1 ys

theorem runs_sound {m n : Nat} {x : Cell} {xs : List Cell} (ok : runs m x n xs = true) :
    ∀ z ∈ x::xs, m ≤ xs.count z + (if x = z then n else 0) := by
  induction xs generalizing x n with
  | nil =>
    intro z mem
    have e := List.mem_singleton.mp mem
    simpa [e] using of_decide_eq_true (show decide (m ≤ n) = true from ok)
  | cons y ys ih =>
    intro z mem
    rw [runs] at ok
    split at ok
    next eq =>
      subst y
      have found : z ∈ x::ys := by simpa using mem
      have later := ih ok z found
      rw [List.count_cons]
      simp only [beq_iff_eq]
      by_cases same : x = z <;> simp only [same,ite_true,ite_false] at later ⊢ <;> omega
    next ne =>
      obtain ⟨short,rest⟩ := Bool.and_eq_true_iff.mp ok
      have bound := of_decide_eq_true short
      rcases List.mem_cons.mp mem with eq | found
      · subst z
        simp only [ite_true]
        omega
      · have later := ih rest z found
        rw [List.count_cons]
        simp only [beq_iff_eq]
        omega

def lex (a b : Cell) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Structural recursion makes both operations reducible in the kernel.
Exhausting the budget preserves the multiset, so it cannot forge a bound. -/
def merge : Nat → List Cell → List Cell → List Cell
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if lex x y then x :: merge k xs (y::ys) else y :: merge k (x::xs) ys

theorem merge_perm (k : Nat) (xs ys : List Cell) :
    (merge k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact .refl _
  | succ k ih =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge]
        split
        · exact .cons x (ih _ _)
        · exact List.perm_cons_append_cons y (ih (x::xs) ys)

def sort : Nat → List Cell → List Cell
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | k+1, x::y::ys =>
    let xs := x::y::ys
    let n := xs.length
    merge n (sort k (xs.take (n/2))) (sort k (xs.drop (n/2)))

theorem sort_perm (k : Nat) (xs : List Cell) : (sort k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    match xs with
    | [] | [_] => exact .refl _
    | x::y::ys =>
      rw [sort]
      exact (merge_perm _ _ _).trans ((List.Perm.append (ih _) (ih _)).trans
        (by rw [List.take_append_drop]))

def enough (m : Nat) : List Cell → Bool
  | [] => true
  | x::xs => runs m x 1 xs

theorem enough_sound {m : Nat} {xs : List Cell} (ok : enough m xs = true) :
    ∀ z ∈ xs, m ≤ xs.count z := by
  cases xs with
  | nil => simp
  | cons x xs =>
    intro z mem
    rw [List.count_cons]
    simp only [beq_iff_eq]
    exact runs_sound (n := 1) ok z mem

/-- One counted key witnesses the upper bound. A singleton needs no sort. -/
def check (xs : List Cell) (m : Nat) (key : Cell) : Bool :=
  decide (0 < m) && (xs.count key == m) && (m == 1 || enough m (sort (xs.length.log2+1) xs))

theorem sound {xs : List Cell} {m : Nat} {key : Cell}
    (ok : check xs m key = true) : checkMinimum xs m = true := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨pos,eq⟩,test⟩ := ok
  apply checkMinimum_iff.mpr
  refine ⟨?_,key,List.count_pos_iff.mp (eq.symm ▸ pos : 0 < xs.count key),eq⟩
  intro z mem
  rcases test with rfl | yes
  · exact List.count_pos_iff.mpr mem
  · have perm := sort_perm (xs.length.log2+1) xs
    rw [← perm.count_eq z]
    exact enough_sound yes z (perm.mem_iff.mpr mem)

end TurmiteInterop.Itinerary.Grouped
