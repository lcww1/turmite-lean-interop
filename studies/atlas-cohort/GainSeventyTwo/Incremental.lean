import GainFortyEight.Fixed

/-! Test a single interval of peak profile sizes while updating only
the undominated points. The earlier specification is recovered at
every prefix without recomputing all pairwise comparisons there. -/
namespace AtlasFrontier.GainSeventyTwo.Incremental
open TurmiteInterop GainForty.Records
set_option autoImplicit false

def insert (zs : List Cell) (z : Cell) :=
  zs.filter (fun a => decide (z.1 ≤ a.1 → a.2 ≤ z.2 → z=a)) ++ [z]

def fresh (zs : List Cell) (z : Cell) :=
  zs.all fun a => decide (a.1 ≤ z.1 → z.2 ≤ a.2 → False)

def valid (cut : Int) (k : Nat) (zs : List Cell) :=
  decide (zs.length ≤ k ∧ zs.Nodup) && zs.all fun z => decide (z.1 ≤ cut)

def run (cut : Int) (k lo hi : Nat) (time : Nat) (front : List Cell) : Log → Bool
  | [] => valid cut k front && decide (front.length < k ∧ hi < time)
  | (t,z)::xs =>
    valid cut k front &&
    decide (time ≤ t ∧
      (if front.length = k then lo < time ∧ t ≤ hi else t ≤ lo ∨ hi < time)) &&
    fresh front z && run cut k lo hi (t+1) (insert front z) xs

variable {cut : Int} {k lo hi t n : Nat} {front zs : List Cell} {z : Cell} {xs : Log}

private theorem ordered (ok : run cut k lo hi t front xs = true) (e : Nat × Cell)
    (mem : e ∈ xs) : t ≤ e.1 := by
  induction xs generalizing t front with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨i,w⟩ := a
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ok.1.1.2.1
    have := ih ok.2 rest
    omega

def Covers (zs : List Cell) := ∀ a ∈ zs, Answer (skyline zs) a

private theorem update (cover : Covers zs) (ok : fresh (skyline zs) z = true) :
    skyline (zs ++ [z]) = insert (skyline zs) z := by
  have last : ((zs ++ [z]).all fun a => decide (a.1 ≤ z.1 → z.2 ≤ a.2 → a=z)) = true := by
    simp only [List.all_eq_true,decide_eq_true_eq,List.mem_append,List.mem_singleton]
    intro a mem left high
    rcases mem with old|same
    · obtain ⟨b,hb,l,h⟩ := cover _ old
      have blocked := of_decide_eq_true (List.all_eq_true.mp ok _ hb)
      exact False.elim (blocked (by omega) (by omega))
    exact same
  unfold skyline insert
  rw [List.filter_append,List.filter_cons,ite_eq_left last,List.filter_nil,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  simp [List.all_append,Bool.and_comm]

private theorem kept (cover : Covers zs) (ok : fresh (skyline zs) z = true) :
    Covers (zs ++ [z]) := by
  intro a mem
  rw [update cover ok]
  have added : z ∈ insert (skyline zs) z := List.mem_append.mpr (Or.inr (by simp))
  rcases List.mem_append.mp mem with old|endOnly
  · obtain ⟨b,hb,left,high⟩ := cover _ old
    by_cases top : z.1 ≤ b.1 ∧ b.2 ≤ z.2
    · exact ⟨z,added,by omega,by omega⟩
    exact ⟨b,List.mem_append.mpr (Or.inl (List.mem_filter.mpr
      ⟨hb,decide_eq_true (by intro l h;omega)⟩)),left,high⟩
  rw [List.mem_singleton.mp endOnly]
  exact ⟨z,added,Int.le_refl _,Int.le_refl _⟩

private theorem correct (cover : Covers zs) (ok : valid cut k (skyline zs) = true) :
    test cut k zs = true := by
  refine Bool.and_eq_true_iff.mpr ⟨ok,?_⟩
  apply List.all_eq_true.mpr
  intro a mem
  obtain ⟨b,hb,h⟩ := cover a mem
  exact List.any_eq_true.mpr ⟨b,hb,decide_eq_true h⟩

theorem at_prefix (cover : Covers zs) (ok : run cut k lo hi t (skyline zs) xs = true)
    (le : t ≤ n) :
    test cut k (zs ++ points xs n) = true ∧
    ((skyline (zs ++ points xs n)).length = k ↔ lo < n ∧ n ≤ hi) := by
  induction xs generalizing t zs with
  | nil =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [points,List.filter_nil,List.map_nil,List.append_nil]
    exact ⟨correct cover ok.1,by omega⟩
  | cons a xs ih =>
    obtain ⟨u,z⟩ := a
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases past : u < n
    · have same : zs ++ points ((u,z)::xs) n = (zs ++ [z]) ++ points xs n := by
        simp [points,past]
      rw [same]
      apply ih (kept cover ok.1.2) (t := u+1) _ (by omega)
      rw [update cover ok.1.2]
      exact ok.2
    have empty : points ((u,z)::xs) n = [] := by
      have rest : xs.filter (fun e => decide (e.1 < n)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e mem
        obtain ⟨inside,before⟩ := List.mem_filter.mp mem
        have := ordered ok.2 _ inside
        have := of_decide_eq_true before
        omega
      simp [points,past,rest]
    rw [empty,List.append_nil]
    refine ⟨correct cover ok.1.1.1,?_⟩
    have timing := ok.1.1.2.2
    split at timing <;> omega

theorem certify (ok : run cut k lo hi 0 [] xs = true) :
    check cut k xs = true ∧ ∀ m, ((profile xs m).length = k ↔ lo < m ∧ m ≤ hi) := by
  have each (m : Nat) := at_prefix (zs := []) (by simp [Covers]) ok (Nat.zero_le m)
  simp only [List.nil_append] at each
  exact ⟨List.all_eq_true.mpr (fun m _ => (each m).1),fun m => (each m).2⟩

end AtlasFrontier.GainSeventyTwo.Incremental
