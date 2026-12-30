import GainTwentyFour.Late

/-! All four starts at every positive lag, for arbitrary successful
finite tapes and for the supplied late tape. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop Columns LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536

/-- The offset is zero at the approach, and 85 for the supplied tape.
Lag and drift must be positive multiples of 204 and (−2, 2) together. -/
def Clocks (s : State) (offset : Nat) := ∀ t p d, 0 < p →
  (Translates w s t p d ↔ offset+11 ≤ t ∧ Lag p d) ∧
  (Poses w s t p d ↔ offset+12 ≤ t ∧ Lag p d) ∧
  (Repeats w s t p d ↔ offset+62 ≤ t ∧ Lag p d) ∧
  ((∃ W, SeedRectangle w s t p d W) ↔ offset+110 ≤ t ∧ Lag p d)

private theorem collect {s : State} {offset : Nat} (early : offset+62 ≤ 204)
    (allowed : ∀ {t p d}, 0 < p → Translates w s t p d → Lag p d)
    (starts : ∀ t,
      (Translates w s t 204 band.drift ↔ offset+11 ≤ t) ∧
      (Poses w s t 204 band.drift ↔ offset+12 ≤ t) ∧
      (Repeats w s t 204 band.drift ↔ offset+62 ≤ t))
    (rect : ∀ t p d, (∃ W, SeedRectangle w s t p d W) ↔ offset+110 ≤ t ∧ Lag p d) :
    Clocks s offset := by
  intro t p d hp
  have rectangles := rect t p d
  by_cases lag : Lag p d
  · simp only [lag,and_true] at rectangles ⊢
    obtain ⟨k,rfl,rfl⟩ := lag
    have tail := (starts (offset+62)).2.2.mpr (Nat.le_refl _)
    obtain ⟨a,b,c⟩ := multiples tail (by omega : offset+62 ≤ t+204) k
    rw [a,b,c]
    exact ⟨(starts t).1,(starts t).2.1,(starts t).2.2,rectangles⟩
  have no : ¬ Translates w s t p d := fun h => lag (allowed hp h)
  exact ⟨iff_of_false no (fun h => lag h.2),
    iff_of_false (fun h => no (fun i hi => (h i hi).1)) (fun h => lag h.2),
    iff_of_false (fun h => no (fun i hi => (h i hi).1)) (fun h => lag h.2),rectangles⟩

theorem Columns.Candidate.clocks {s : State} (c : Candidate s) (finite : Painted s) :
    Clocks s 0 :=
  collect (by decide) (fun hp tr => c.allowed_lag finite hp tr) c.onsets (c.spectrum finite)

theorem clocks (n : Fin 729) : Clocks (family n) 0 :=
  (candidate n).clocks (prepared _).2.1

namespace Supplied
theorem clocks : Clocks input 85 := by
  refine collect (by decide) ?_ onsets spectrum
  intro t p d hp tr
  apply candidate_ok.allowed_lag finite (t := t) hp
  intro j hj
  have h := tr (85+j) (by omega)
  dsimp only [pos] at h
  rw [Nat.add_assoc,resume,resume] at h
  exact h

end Supplied
end AtlasFrontier.GainTwentyFour
