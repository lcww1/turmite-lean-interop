import PilotForty.Menu

/-! Two capacities for three possible demands, for any finite sample list.

When the largest level occurs, an optimal pair either raises the lowest
level to the middle one or raises the middle level to the top. The cheaper
of the two products (frequency times gap) determines the optimum. This
argument allows repeated samples and arbitrary numerical capacities. -/
namespace AtlasFrontier.ThreeLevels
open PilotForty (tight_sum)
set_option autoImplicit false

def total (ts : List Nat) (d : Nat → Nat) := (ts.map d).sum

def raiseTo (a b : Nat) (d : Nat → Nat) (t : Nat) :=
  if d t = a then b else d t

def fee (ts : List Nat) (d : Nat → Nat) (a b : Nat) :=
  ts.countP (fun t => d t == a) * (b-a)

def Usable (ts : List Nat) (d p : Nat → Nat) :=
  ∃ menu : List Nat, menu.length ≤ 2 ∧ ∀ t ∈ ts, p t ∈ menu ∧ d t ≤ p t

theorem raising (ts : List Nat) (d : Nat → Nat) {a b : Nat} (ab : a ≤ b) :
    total ts (raiseTo a b d) = total ts d + fee ts d a b := by
  induction ts with
  | nil => simp [total,fee]
  | cons t ts ih =>
    unfold total fee at *
    simp only [List.map_cons,List.sum_cons,ih,List.countP_cons]
    by_cases eq : d t = a
    · simp [raiseTo,eq,Nat.add_mul]
      omega
    · simp [raiseTo,eq]
      omega

theorem either_one {lo hi x : Nat} {ns : List Nat} (bound : ns.length ≤ 2)
    (small : lo ∈ ns) (large : hi ∈ ns) (lt : lo < hi) (hx : x ∈ ns) :
    x = lo ∨ x = hi := by
  match ns with
  | [] | [_] | [_,_] | _::_::_::_ =>
    simp at bound small large hx <;> omega

theorem dichotomy {ts : List Nat} {d p : Nat → Nat} {a b c : Nat}
    (bc : b < c) (peak : ∃ t ∈ ts, d t = c) (ok : Usable ts d p) :
    (∀ t ∈ ts, raiseTo a b d t ≤ p t) ∨ (∀ t ∈ ts, raiseTo b c d t ≤ p t) := by
  obtain ⟨ns,bound,uses⟩ := ok
  by_cases low : ∃ t ∈ ts, p t < b
  · right
    obtain ⟨i,hi,lt⟩ := low
    obtain ⟨j,hj,eq⟩ := peak
    obtain ⟨large,high⟩ := uses j hj
    intro t ht
    obtain ⟨mem,le⟩ := uses t ht
    have := either_one bound (uses i hi).1 large (by omega) mem
    unfold raiseTo
    split <;> omega
  · left
    intro t ht
    have hi : b ≤ p t := Nat.le_of_not_gt (fun h => low ⟨t,ht,h⟩)
    have le := (uses t ht).2
    unfold raiseTo
    split <;> omega

/-- Exact two-capacity optimum. The alternatives describe *all* optimal
price sequences, including the case of equal products. -/
theorem optimal {ts : List Nat} {d : Nat → Nat} {a b c : Nat}
    (ab : a < b) (bc : b < c)
    (levels : ∀ t ∈ ts, d t ∈ [a,b,c]) (peak : ∃ t ∈ ts, d t = c) :
    let l := fee ts d a b
    let r := fee ts d b c
    let best := total ts d + min l r
    (∃ p, Usable ts d p ∧ total ts p = best) ∧
    ∀ p, Usable ts d p → best ≤ total ts p ∧
      (total ts p = best ↔
        (l ≤ r ∧ ∀ t ∈ ts, p t = raiseTo a b d t) ∨
        (r ≤ l ∧ ∀ t ∈ ts, p t = raiseTo b c d t)) := by
  have left := raising ts d (Nat.le_of_lt ab)
  have right := raising ts d (Nat.le_of_lt bc)
  dsimp only
  constructor
  · by_cases choose : fee ts d a b ≤ fee ts d b c
    · refine ⟨raiseTo a b d,⟨[b,c],by simp,?_⟩,by rw [left,Nat.min_eq_left choose]⟩
      intro t ht
      have h := levels t ht
      simp [raiseTo] at h ⊢
      split <;> omega
    · refine ⟨raiseTo b c d,⟨[a,c],by simp,?_⟩,by rw [right,Nat.min_eq_right (by omega)]⟩
      intro t ht
      have h := levels t ht
      simp [raiseTo] at h ⊢
      split <;> omega
  intro p ok
  have either := dichotomy (a := a) bc peak ok
  constructor
  · rcases either with h | h
    · have lo : total ts (raiseTo a b d) ≤ total ts p := (tight_sum h).1
      omega
    · have lo : total ts (raiseTo b c d) ≤ total ts p := (tight_sum h).1
      omega
  constructor
  · intro best
    rcases either with h | h
    · have lo : total ts (raiseTo a b d) ≤ total ts p := (tight_sum h).1
      have eq : total ts (raiseTo a b d) = total ts p := by omega
      exact Or.inl ⟨by omega,fun t ht => ((tight_sum h).2 eq t ht).symm⟩
    · have lo : total ts (raiseTo b c d) ≤ total ts p := (tight_sum h).1
      have eq : total ts (raiseTo b c d) = total ts p := by omega
      exact Or.inr ⟨by omega,fun t ht => ((tight_sum h).2 eq t ht).symm⟩
  · rintro (⟨le,h⟩ | ⟨le,h⟩)
    · have eq : total ts p = total ts (raiseTo a b d) := congrArg List.sum (List.map_congr_left h)
      rw [eq,left,Nat.min_eq_left le]
    · have eq : total ts p = total ts (raiseTo b c d) := congrArg List.sum (List.map_congr_left h)
      rw [eq,right,Nat.min_eq_right le]

end AtlasFrontier.ThreeLevels
