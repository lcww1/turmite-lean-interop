import Sample418
import Short3500
import ByLength
import Sample427.Link
import Sample427.Minimum

/-! Nine more literal blank proofs. Retain the first 418 in their original
order, then the seven short walks and two length-filtered comparisons. -/
namespace AtlasFrontier.Sample427
open Short16 (Entry unique count)
open Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
open TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def additions := Short3500.more ++ ByLength.rows
def rows := Sample418.rows ++ additions

theorem batch :
    unique additions ∧ count additions = ⟨9,33534960,28428,288,293,5,2,3,4,1⟩ ∧
    (additions.map fun r => r.c.delay).sum = 3014 := by decide +kernel

theorem aggregate : unique rows ∧
    count rows = ⟨427,270390496,1436576,10910,11107,285,92,215,236,26⟩ ∧
    (rows.map fun r => r.c.delay).sum = 146325 ∧
    (rows.map Entry.wrap).sum = 173 ∧ (rows.map Entry.pairedCount).sum = 24 ∧
    (rows.countP fun r => decide (r.c.lag < Short2500.wait r)) = 8 := by
  exact ⟨Short1300.unique_append Sample418.aggregate.1 batch.1
    (by decide +kernel),by decide +kernel⟩

theorem records :
    (rows.all fun r => decide (Short2500.wait r ≤ 1694 ∧ r.c.delay ≤ 9404)) = true ∧
    ((rows.filter fun r => Short2500.wait r == 1694).map fun r => r.c.spelling) =
      ["LLRLRRLLRLLLLLL"] ∧
    ((rows.filter fun r => r.c.delay == 9404).map fun r => r.c.spelling) =
      ["LRLRLRLRRRRRLLL"] := by decide +kernel

theorem short_support : Short3500.more.all (Short2500.supported []) = true := by decide +kernel

theorem no_three {r : Entry} {a b c : Nat} (mem : r ∈ rows)
    (h : Levels (plan r) (direction r.c.drift) a b c)
    (s : a < span r.c.drift) (t : b < a) (u : c < b) : False := by
  rcases List.mem_append.mp mem with old | new
  · exact Sample418.no_three old h s t u
  rcases List.mem_append.mp new with short | group
  · exact Short2500.exclude (List.all_eq_true.mp short_support r short) h s t u
  exact (Nat.ne_of_lt s) (ByLength.exact_levels group h).1

theorem spatial {r : Entry} (mem : r ∈ rows) :
    let v := r.c.drift
    let d := span v
    let g := direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Levels (plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) := by
  rcases List.mem_append.mp mem with old | new
  · exact Sample418.spatial old
  rcases List.mem_append.mp new with short | group
  · exact Short2500.spectrum_of_supported (List.all_eq_true.mp short_support r short)
  obtain ⟨prim,eq,ord,levels⟩ := ByLength.spatial group
  have pos : 0 < span r.c.drift :=
    Nat.pos_of_ne_zero (fun h => r.moves (by rw [← eq,h];simp [scale]))
  exact ⟨prim,eq,ord,_,_,_,pos,pos,pos,levels,⟨Nat.dvd_refl _,Nat.dvd_refl _,Nat.dvd_refl _⟩,
    Or.inl rfl⟩

theorem afterwards {r : Entry} (mem : r ∈ additions) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  rcases List.mem_append.mp mem with short | group
  · exact Short3500.passing short S
  exact ByLength.passes group S

theorem interrupted {r : Entry} (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result ∨
    r = Short2500.LLRLRLLLLRLRLR.result := by
  constructor
  · intro lost
    rcases List.mem_append.mp mem with prior | more
    · exact (Sample418.interrupted prior).mp lost
    · obtain ⟨s,lo,no⟩ := lost
      exact (no ((afterwards more s).mpr lo)).elim
  · intro h
    have prior : r ∈ Sample418.rows := by
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      left
      rcases h with rfl | rfl | rfl
      · exact Short2500.three.1
      · exact Short2500.three.2.1
      · exact Short2500.three.2.2
    exact (Sample418.interrupted prior).mpr h

/-- The same three paths regain a witness common to *every* multiple
at some start after the first passing rectangle. -/
theorem regained {r : Entry} (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ Sample418.Universal r S) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result ∨
    r = Short2500.LLRLRLLLLRLRLR.result := by
  rw [← interrupted mem]
  apply exists_congr
  intro S
  apply and_congr_right
  intro lo
  exact Sample418.universal r (Nat.le_trans (Nat.le_add_right _ _) lo)

end AtlasFrontier.Sample427
