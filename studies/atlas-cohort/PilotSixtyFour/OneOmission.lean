import PilotFiftySix.ThreeLevels

/-! Removing one capacity from any finite ladder of demands.

The candidate to drop need not be the rarest demand. The applicable cost
is its frequency multiplied by the distance to the next larger demand.
Repeated sample indices and ties are allowed throughout. -/
namespace AtlasFrontier.OneOmission
open PilotForty (down down_mem down_le tight_sum)
open ThreeLevels (total fee raiseTo raising)
set_option autoImplicit false

/-- The list may be in any order. Every non-maximum level has a least
strictly greater level, given by `succ`. -/
structure Ladder (levels : List Nat) (peak : Nat) (succ : Nat → Nat) : Prop where
  unique : levels.Nodup
  upper : ∀ x ∈ levels, x ≤ peak
  step : ∀ x ∈ levels, x ≠ peak →
    x < succ x ∧ succ x ∈ levels ∧ ∀ y ∈ levels, x < y → succ x ≤ y

def Fits (levels ts : List Nat) (d p : Nat → Nat) :=
  ∃ ns : List Nat, ns.length < levels.length ∧ ∀ t ∈ ts, p t ∈ ns ∧ d t ≤ p t

variable {levels ts : List Nat} {d p succ : Nat → Nat} {peak a : Nat}

/-- Dropping any non-maximum level gives a feasible assignment. -/
theorem attainable (L : Ladder levels peak succ) (ok : ∀ t ∈ ts, d t ∈ levels)
    (mem : a ∈ levels) (ne : a ≠ peak) :
    Fits levels ts d (raiseTo a (succ a) d) ∧
    total ts (raiseTo a (succ a) d) = total ts d + fee ts d a (succ a) := by
  obtain ⟨lt,here,_⟩ := L.step _ mem ne
  refine ⟨⟨levels.erase a,?_,?_⟩,raising _ _ (Nat.le_of_lt lt)⟩
  · rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  · intro t ht
    rw [L.unique.mem_erase_iff]
    unfold raiseTo
    split
    · exact ⟨⟨by omega,here⟩,by omega⟩
    · exact ⟨⟨by assumption,ok t ht⟩,Nat.le_refl _⟩

/-- Round each offered capacity down to a demand it can serve.
Some demand is absent, and the observed maximum cannot be absent. -/
theorem omitted (L : Ladder levels peak succ) (ok : ∀ t ∈ ts, d t ∈ levels)
    (hit : ∃ t ∈ ts, d t = peak) (valid : Fits levels ts d p) :
    ∃ x ∈ levels, x ≠ peak ∧ ∀ t ∈ ts, raiseTo x (succ x) d t ≤ p t := by
  obtain ⟨ns,lt,cover⟩ := valid
  let rounded := ns.map (down levels)
  have missing : ∃ x ∈ levels, x ∉ rounded := by
    apply Classical.byContradiction
    intro no
    have sub : levels ⊆ rounded := fun x hx =>
      Classical.byContradiction fun h => no ⟨x,hx,h⟩
    have le := List.Nodup.length_le_of_subset L.unique sub
    rw [show rounded.length = ns.length by simp [rounded]] at le
    omega
  obtain ⟨x,hx,absent⟩ := missing
  have lower (t : Nat) (ht : t ∈ ts) :
      d t ≤ down levels (p t) ∧ down levels (p t) ∈ levels ∧ down levels (p t) ∈ rounded := by
    obtain ⟨present,ge⟩ := cover _ ht
    obtain ⟨lo,mem⟩ := down_mem (ok _ ht) ge
    exact ⟨lo,mem,List.mem_map_of_mem present⟩
  have ne : x ≠ peak := by
    obtain ⟨i,hi,top⟩ := hit
    obtain ⟨lo,mem,offered⟩ := lower i hi
    have := L.upper _ mem
    intro eq
    exact absent ((show down levels (p i) = x by omega) ▸ offered)
  refine ⟨x,hx,ne,?_⟩
  intro t ht
  obtain ⟨lo,mem,here⟩ := lower t ht
  apply Nat.le_trans _ (down_le levels (p t))
  unfold raiseTo
  split
  · have diff : x ≠ down levels (p t) := fun eq => absent (eq.symm ▸ here)
    exact (L.step _ hx ne).2.2 _ mem (by omega)
  · exact lo

/-- If `a` minimizes the frequency-times-gap cost, raising precisely that
level is optimal. Every optimal sequence comes from some minimizer. -/
theorem optimal (L : Ladder levels peak succ) (ok : ∀ t ∈ ts, d t ∈ levels)
    (hit : ∃ t ∈ ts, d t = peak) (mem : a ∈ levels) (ne : a ≠ peak)
    (least : ∀ x ∈ levels, x ≠ peak → fee ts d a (succ a) ≤ fee ts d x (succ x)) :
    let best := total ts d + fee ts d a (succ a)
    (Fits levels ts d (raiseTo a (succ a) d) ∧ total ts (raiseTo a (succ a) d) = best) ∧
    ∀ p, Fits levels ts d p → best ≤ total ts p ∧
      (total ts p = best ↔ ∃ x ∈ levels, x ≠ peak ∧
        fee ts d x (succ x) = fee ts d a (succ a) ∧
        ∀ t ∈ ts, p t = raiseTo x (succ x) d t) := by
  refine ⟨attainable L ok mem ne,?_⟩
  intro p valid
  obtain ⟨x,hx,small,h⟩ := omitted L ok hit valid
  have le : total ts (raiseTo x (succ x) d) ≤ total ts p := (tight_sum h).1
  have exactCost := (attainable L ok hx small).2
  have cmp := least x hx small
  refine ⟨by omega,?_,?_⟩
  · intro best
    have eq : total ts (raiseTo x (succ x) d) = total ts p := by omega
    exact ⟨x,hx,small,by omega,fun t ht => ((tight_sum h).2 eq t ht).symm⟩
  · rintro ⟨y,hy,ho,eq,same⟩
    have e : total ts p = total ts (raiseTo y (succ y) d) :=
      congrArg List.sum (List.map_congr_left same)
    rw [e,(attainable L ok hy ho).2,eq]

end AtlasFrontier.OneOmission
