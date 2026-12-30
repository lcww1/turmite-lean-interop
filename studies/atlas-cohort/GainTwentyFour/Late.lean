import GainTwentyFour.Supplied
import GainTwentyFour.Rectangles

/-! Exact starts relative to the supplied 147-move segment. -/
namespace AtlasFrontier.GainTwentyFour.Supplied
open TurmiteInterop TurmiteInterop.SparseReplay LastFailure.LLRRLLR Columns
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev input := decode frame GainOnly.late

theorem resume (i : Nat) : walk w input (85+i) = walk w proposed i := by
  induction i with
  | zero => exact guarded.segment.destination
  | succ i ih => exact congrArg (step w) ih

private theorem tail {a b : Nat → Prop} {r : Nat} (positive : 0 < r)
    (join : ∀ i, a (85+i) ↔ b i) (starts : ∀ k, (∀ i, k ≤ i → b i) ↔ r ≤ k) (t : Nat) :
    (∀ i, t ≤ i → a i) ↔ 85+r ≤ t := by
  constructor
  · intro h
    have v := (starts (t-85)).mp fun i hi => (join i).mp (h (85+i) (by omega))
    omega
  intro h i hi
  rw [show i = 85+(i-85) by omega,join]
  exact (starts r).mpr (Nat.le_refl _) _ (by omega)

attribute [local irreducible] walk

/-- Relative to the supplied state, the least-lag comparisons have
their last failures at 95, 96 and 146. -/
theorem onsets (t : Nat) :
    (Translates w input t 204 band.drift ↔ 96 ≤ t) ∧
    ((∀ j, t ≤ j → Paired input j) ↔ 97 ≤ t) ∧
    (Repeats w input t 204 band.drift ↔ 147 ≤ t) := by
  unfold Translates Repeats
  refine ⟨?_,?_,?_⟩
  · refine tail (r := 11) (by decide) ?_ (fun k => (candidate_ok.onsets k).1) t
    intro i
    dsimp only [pos]
    rw [Nat.add_assoc,resume,resume]
  · refine tail (r := 12) (by decide) ?_ (fun k => (candidate_ok.onsets k).2.1) t
    intro i
    dsimp only [Paired,pos,dir]
    rw [Nat.add_assoc,resume,resume]
  · refine tail (r := 62) (by decide) ?_ (fun k => (candidate_ok.onsets k).2.2) t
    intro i
    dsimp only [pos,dir,old]
    rw [Nat.add_assoc,resume,resume]

/-- The first rectangle relative to the supplied tape starts at 195,
and every positive multiple has exactly this same threshold. -/
theorem spectrum (t p : Nat) (d : Cell) :
    (∃ W, SeedRectangle w input t p d W) ↔
    195 ≤ t ∧ ∃ k, p = 204*(k+1) ∧ d = Itinerary.scale band.drift (k+1) := by
  by_cases ge : 85 ≤ t
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ge
    have h : walk w input 85 = proposed := guarded.segment.destination
    simp only [SeedRectangle.resume,h]
    rw [candidate_ok.spectrum finite]
    exact and_congr_left fun _ => by omega
  refine iff_of_false ?_ (fun h => by omega)
  rintro ⟨W,r⟩
  have tr : Repeats w proposed 0 p d := by
    intro i _
    have h := r.repeats (85+i) (by omega)
    dsimp only [pos,dir,old] at h
    rw [Nat.add_assoc,resume,resume] at h
    exact h
  have lo := (candidate_ok.admissible finite r.positive tr).1
  omega

theorem rectangle (t : Nat) : (∃ W, SeedRectangle w input t 204 band.drift W) ↔ 195 ≤ t := by
  rw [spectrum]
  exact ⟨And.left,fun le => ⟨le,0,by decide,by decide⟩⟩

theorem any_rectangle (t : Nat) : (∃ p d W, SeedRectangle w input t p d W) ↔ 195 ≤ t := by
  constructor
  · rintro ⟨p,d,h⟩
    exact ((spectrum _ _ _).mp h).1
  intro le
  exact ⟨204,band.drift,(rectangle t).mpr le⟩

end AtlasFrontier.GainTwentyFour.Supplied
