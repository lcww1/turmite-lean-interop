import GainFiftySix.Eligibility
import TurmiteInterop.Itinerary

/-! A timed dominance record gives a first visit. A second guard
rules out later visits, including repeats of the same coordinate. -/
namespace AtlasFrontier.GainFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR GainForty.Records GainTwentyFour.Columns
set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
attribute [local irreducible] walk

abbrev path := pos w blank
def dry (z : Cell) := decide (-169 < z.1 ∨ z.2 < 90)

theorem restricted {t n : Nat} {a b : Snapshot}
    (late : 58337301 < t) (step : Guarded (permitted t) grid w a b n) :
    Guarded dry grid w a b n := by
  apply step.weaken
  intro z _ ok
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,dry] at ok ⊢
  omega

/-- Departure, not arrival, is the clock used by the sample. -/
def Once := ∀ i, i < 58720256 →
    ((path i).1 ≤ -169 ∧ 90 ≤ (path i).2 ↔ i = 58337301)

theorem contact (h : Cover path 58720256 (-169) ledger) :
    path 58337301 = (-169,90) :=
  h.occurs (58337301,(-169,90)) (by decide +kernel)

private theorem isolated_at {p : Nat → Cell} (h : Cover p 58720256 (-169) ledger)
    (hit : p 58337301 = (-169,90))
    (after : ∀ j, j < 382954 → dry (p (58337302+j)) = true) :
    ∀ i, i < 58720256 → ((p i).1 ≤ -169 ∧ 90 ≤ (p i).2 ↔ i = 58337301) := by
  intro i hi
  constructor
  · rintro ⟨west,north⟩
    obtain ⟨e,mem,time,_,up⟩ := h.covers i hi west
    rw [top_record mem (Int.le_trans north up)] at time
    change 58337301 < i + 1 at time
    by_cases later : 58337302 ≤ i
    · have out := after (i-58337302) (by omega)
      rw [show 58337302+(i-58337302)=i by omega] at out
      simp only [dry,decide_eq_true_eq] at out
      omega
    omega
  · rintro rfl
    rw [hit]
    decide

theorem isolated (h : Cover path 58720256 (-169) ledger)
    (before : Segment grid w initial at58337302 58337302)
    (suffix : Guarded dry grid w at58337302 at58720256 382954) : Once := by
  refine isolated_at h (contact h) ?_
  intro j lt
  have align : path (58337302+j) = pos w (decode grid at58337302) j :=
    congrArg State.cell (before.resume j)
  exact (congrArg dry align).trans (suffix.inside j lt)

/-- This rank lemma works for an arbitrary path with an isolated departure. -/
theorem single_rank {p : Nat → Cell} {z : Cell} {n j : Nat}
    (unique : ∀ i, i < n → (z = p i ↔ z = p j ∧ i = j)) :
    Itinerary.rank p z n = if z = p j ∧ j < n then 1 else 0 := by
  induction n with
  | zero => simp [Itinerary.rank]
  | succ n ih =>
    rw [Itinerary.rank,ih (fun i hi => unique i (by omega))]
    simp only [unique n (by omega)]
    by_cases same : z = p j
    · simp only [same,true_and]
      by_cases now : n = j
      · subst j
        simp
      by_cases old : j < n
      · simp only [ite_eq_right now,ite_eq_left old,ite_eq_left (show j < n+1 by omega)]
      simp only [ite_eq_right now,ite_eq_right old,ite_eq_right (show ¬ j < n+1 by omega)]
    simp only [same,false_and,ite_false]

theorem quadrant_rank (one : Once) (hit : path 58337301 = (-169,90))
    {n : Nat} (le : n ≤ 58720256) {z : Cell} (west : z.1 ≤ -169) (north : 90 ≤ z.2) :
    Itinerary.rank path z n = if z = (-169,90) ∧ 58337301 < n then 1 else 0 := by
  rw [← hit]
  apply single_rank
  intro i hi
  constructor
  · rintro rfl
    have eq := (one i (by omega)).mp ⟨west,north⟩
    exact ⟨congrArg path eq,eq⟩
  · rintro ⟨eq,rfl⟩
    exact eq

theorem quadrant_phase (one : Once) (hit : path 58337301 = (-169,90))
    {n : Nat} (le : n ≤ 58720256) {z : Cell} (west : z.1 ≤ -169) (north : 90 ≤ z.2) :
    (walk w blank n).symbols z = if z = (-169,90) ∧ 58337301 < n then 1 else 0 := by
  change ink w blank n z = _
  rw [Itinerary.ink_rank (X := path) (valid_blank w) (fun _ _ => rfl),quadrant_rank one hit le west north]
  split <;> rfl

theorem probe_once (one : Once) (hit : path 58337301 = (-169,90))
    {i : Nat} (lt : i < 58720256) : path i ∈ sample ↔ i = 58337301 := by
  rw [sampled]
  constructor
  · intro h
    apply (one _ lt).mp
    unfold region at h
    omega
  · rintro rfl
    rw [hit]
    decide

end AtlasFrontier.GainFiftySix
