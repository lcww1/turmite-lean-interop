import PilotFiftySix.ThreeLevels

/-! Offer at most two capacities for a finite list of demands.

The peak demand must occur. Test each candidate lower level x by
multiplying its saving per use by the number of demands at most x.
This gives both the optimum and all ties, including repeated samples. -/
namespace AtlasFrontier.TwoCapacities
open PilotForty (down down_mem down_le tight_sum)
open ThreeLevels (total Usable either_one)
set_option autoImplicit false

def assign (x peak : Nat) (d : Nat → Nat) (t : Nat) :=
  if d t ≤ x then x else peak

def saving (ts : List Nat) (d : Nat → Nat) (x peak : Nat) :=
  (ts.map d).countP (fun y => decide (y ≤ x)) * (peak-x)

variable {levels ts : List Nat} {d p : Nat → Nat} {peak a : Nat}

theorem identity (ts : List Nat) (d : Nat → Nat) (le : a ≤ peak) :
    total ts (assign a peak d) + saving ts d a peak = ts.length * peak := by
  induction ts with
  | nil => simp [total,saving]
  | cons t ts ih =>
    unfold total saving at *
    by_cases h : d t ≤ a
    · simp [assign,h,Nat.add_mul] at *
      omega
    · simp [assign,h,Nat.add_mul] at *
      omega

theorem feasible (hi : ∀ t ∈ ts, d t ≤ peak) (a : Nat) :
    Usable ts d (assign a peak d) := by
  refine ⟨[a,peak],Nat.le_refl _,?_⟩
  intro t ht
  unfold assign
  split
  · exact ⟨by simp,by assumption⟩
  · exact ⟨by simp,hi t ht⟩

/-- If the plan ever uses a capacity below the peak, it is the only
such capacity. Round it down to the greatest level it covers. -/
theorem threshold (ok : ∀ t ∈ ts, d t ∈ levels)
    (hit : ∃ t ∈ ts, d t = peak) (valid : Usable ts d p) :
    ∃ x ∈ levels, ∀ t ∈ ts, assign x peak d t ≤ p t := by
  obtain ⟨ns,bound,uses⟩ := valid
  obtain ⟨j,hj,top⟩ := hit
  obtain ⟨large,le⟩ := uses j hj
  by_cases low : ∃ i ∈ ts, p i < peak
  · obtain ⟨i,hi,lt⟩ := low
    obtain ⟨small,ge⟩ := uses i hi
    refine ⟨down levels (p i),(down_mem (ok _ hi) ge).2,?_⟩
    intro t ht
    obtain ⟨here,big⟩ := uses t ht
    have lower := down_le levels (p i)
    rcases either_one bound small large (by omega) here with h | h
    · have below := (down_mem (ok t ht) (show d t ≤ p i by omega)).1
      rw [assign,ite_eq_left below]
      omega
    · unfold assign
      split <;> omega
  · refine ⟨peak,top ▸ ok j hj,?_⟩
    intro t ht
    have h : ¬ p t < peak := fun l => low ⟨t,ht,l⟩
    unfold assign
    split <;> omega

/-- A maximizing threshold attains the largest possible saving over
using the peak everywhere. Equality forces such a threshold at all samples. -/
theorem optimal (hi : ∀ x ∈ levels, x ≤ peak) (ok : ∀ t ∈ ts, d t ∈ levels)
    (hit : ∃ t ∈ ts, d t = peak) (mem : a ∈ levels)
    (most : ∀ x ∈ levels, saving ts d x peak ≤ saving ts d a peak) :
    (Usable ts d (assign a peak d) ∧
      total ts (assign a peak d) + saving ts d a peak = ts.length * peak) ∧
    ∀ p, Usable ts d p →
      total ts (assign a peak d) ≤ total ts p ∧
      (total ts p = total ts (assign a peak d) ↔
        ∃ x ∈ levels, saving ts d x peak = saving ts d a peak ∧
          ∀ t ∈ ts, p t = assign x peak d t) := by
  have eq := identity ts d (hi _ mem)
  refine ⟨⟨feasible (fun t ht => hi _ (ok t ht)) a,eq⟩,?_⟩
  intro p valid
  obtain ⟨x,hx,lower⟩ := threshold ok hit valid
  have le : total ts (assign x peak d) ≤ total ts p := (tight_sum lower).1
  have compare := most x hx
  have ex := identity ts d (hi x hx)
  refine ⟨by omega,?_,?_⟩
  · intro best
    have same : total ts (assign x peak d) = total ts p := by omega
    exact ⟨x,hx,by omega,fun t ht => ((tight_sum lower).2 same t ht).symm⟩
  · rintro ⟨y,hy,score,h⟩
    have same : total ts p = total ts (assign y peak d) :=
      congrArg List.sum (List.map_congr_left h)
    have := identity ts d (hi y hy)
    omega

end AtlasFrontier.TwoCapacities
