import Sample403
import Short3000
import Grouped
import Sample418.Link
import Sample418.Partial
import Sample418.Wait
import Sample418.Proposals
import Sample418.Length
import Sample418.Cheap

/-! 418 distinct spellings. Keep the previous 403 in order and append
thirteen selected by cost, then the two grouped count comparisons. -/
namespace AtlasFrontier.Sample418
open Short16 (Entry unique count)
open Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
open TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- The second diagonal proof uses just two cells and the hull. -/
theorem economical (n : Nat) :
    Along (plan Grouped.LLLLRLLLRRLRRLLL.entry) (1,1) n ↔ 36 ∣ n :=
  two_cells rfl rfl Grouped.LLLLRLLLRRLRRLLL.seg4386833
    Grouped.LLLLRLLLRRLRRLLL.seg4409333 n

def additions := Short3000.more ++ Grouped.rows
def rows := Sample403.rows ++ additions

theorem batch :
    unique additions ∧ count additions = ⟨15,44603392,28066,292,299,9,5,5,8,2⟩ ∧
    (additions.map fun r => r.c.delay).sum = 2536 := by decide +kernel

theorem aggregate : unique rows ∧
    count rows = ⟨418,236855536,1408148,10622,10814,280,90,212,232,25⟩ ∧
    (rows.map fun r => r.c.delay).sum = 143311 ∧
    (rows.map Entry.wrap).sum = 168 ∧ (rows.map Entry.pairedCount).sum = 24 ∧
    (rows.countP fun r => decide (r.c.lag < Short2500.wait r)) = 8 := by
  exact ⟨Short1300.unique_append Sample403.aggregate.1 batch.1
    (by decide +kernel),by decide +kernel⟩

theorem records :
    (rows.all fun r => decide (Short2500.wait r ≤ 1694 ∧ r.c.delay ≤ 9404)) = true ∧
    ((rows.filter fun r => Short2500.wait r == 1694).map fun r => r.c.spelling) =
      ["LLRLRRLLRLLLLLL"] ∧
    ((rows.filter fun r => r.c.delay == 9404).map fun r => r.c.spelling) =
      ["LRLRLRLRRRRRLLL"] := by decide +kernel

theorem short_support : Short3000.more.all (Short2500.supported []) = true := by decide +kernel

theorem no_three {r : Entry} {a b c : Nat} (mem : r ∈ rows)
    (h : Levels (plan r) (direction r.c.drift) a b c)
    (s : a < span r.c.drift) (t : b < a) (u : c < b) : False := by
  rcases List.mem_append.mp mem with old | new
  · exact Sample403.no_three old h s t u
  rcases List.mem_append.mp new with short | group
  · exact Short2500.exclude (List.all_eq_true.mp short_support r short) h s t u
  exact (Nat.ne_of_lt s) (Grouped.exact_levels group h).1

theorem spatial {r : Entry} (mem : r ∈ rows) :
    let v := r.c.drift
    let d := span v
    let g := direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Levels (plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) := by
  rcases List.mem_append.mp mem with old | new
  · exact Sample403.spatial old
  rcases List.mem_append.mp new with short | group
  · exact Short2500.spectrum_of_supported (List.all_eq_true.mp short_support r short)
  obtain ⟨prim,eq,ord,levels⟩ := Grouped.spatial group
  have pos : 0 < span r.c.drift :=
    Nat.pos_of_ne_zero (fun h => r.moves (by rw [← eq,h];simp [scale]))
  exact ⟨prim,eq,ord,_,_,_,pos,pos,pos,levels,⟨Nat.dvd_refl _,Nat.dvd_refl _,Nat.dvd_refl _⟩,
    Or.inl rfl⟩

theorem afterwards {r : Entry} (mem : r ∈ additions) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  rcases List.mem_append.mp mem with short | group
  · exact Short3000.passing short S
  exact Grouped.passes group S

theorem interrupted {r : Entry} (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result ∨
    r = Short2500.LLRLRLLLLRLRLR.result := by
  constructor
  · intro lost
    rcases List.mem_append.mp mem with prior | more
    · exact (Sample403.interrupted prior).mp lost
    · obtain ⟨s,lo,no⟩ := lost
      exact (no ((afterwards more s).mpr lo)).elim
  · intro h
    have prior : r ∈ Sample403.rows := by
      apply List.mem_append.mpr
      left
      rcases h with rfl | rfl | rfl
      · exact Short2500.three.1
      · exact Short2500.three.2.1
      · exact Short2500.three.2.2
    exact (Sample403.interrupted prior).mpr h

/-- The same three paths regain a witness common to *every* multiple
at some start after the first passing rectangle. -/
theorem regained {r : Entry} (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ Universal r S) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result ∨
    r = Short2500.LLRLRLLLLRLRLR.result := by
  rw [← interrupted mem]
  apply exists_congr
  intro S
  apply and_congr_right
  intro lo
  exact universal r (Nat.le_trans (Nat.le_add_right _ _) lo)

end AtlasFrontier.Sample418
