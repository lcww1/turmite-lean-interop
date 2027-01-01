import Short2500
import Short2500Wide.Rows
import Ten.Entry
import Sample403.Wide
import Sample403.Pending

/-! Two wide walks, the fifteen other candidates through 2.5 million
moves and the separate 172-step study. Keep the original 400 in order. -/
namespace AtlasFrontier.Sample403
open Short16 (Entry unique count)
open Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
open TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def pilot := Short2500.first7 ++ Short2500Wide.more
def cohort := Short2500.more ++ Short2500Wide.more
def extra := Short2500Wide.more ++ [Ten.entry]
def rows := Short2500.rows ++ extra

theorem first_nine : unique pilot ∧
    count pilot = ⟨9,19201928,863682,2123,2125,7,0,7,7,1⟩ ∧
    (pilot.all fun r => decide (2000000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2200000)) = true := by
  decide +kernel

theorem seventeen : unique cohort ∧
    count cohort = ⟨17,38108862,872446,2282,2289,14,2,13,10,1⟩ ∧
    (cohort.map fun r => r.c.delay).sum = 17470 ∧
    (cohort.all fun r => decide (2000000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2500000)) = true := by
  decide +kernel

theorem aggregate : unique rows ∧
    count rows = ⟨403,192252144,1380082,10330,10515,271,85,207,224,23⟩ ∧
    (rows.map fun r => r.c.delay).sum = 140775 ∧
    (rows.map Entry.wrap).sum = 161 ∧ (rows.map Entry.pairedCount).sum = 24 ∧
    (rows.countP fun r => decide (r.c.lag < Short2500.wait r)) = 8 := by
  exact ⟨Short2500.fresh_append extra (by decide +kernel) (by decide +kernel),by decide +kernel⟩

theorem records :
    (rows.all fun r => decide (Short2500.wait r ≤ 1694 ∧ r.c.delay ≤ 9404)) = true ∧
    ((rows.filter fun r => Short2500.wait r == 1694).map fun r => r.c.spelling) =
      ["LLRLRRLLRLLLLLL"] ∧
    ((rows.filter fun r => r.c.delay == 9404).map fun r => r.c.spelling) =
      ["LRLRLRLRRRRRLLL"] := by
  decide +kernel

/-- The first spatial reduction is impossible for the 420-step drift
span. For the other two additions, even the divisor chain is impossible. -/
theorem no_three {r : Entry} {a b c : Nat} (mem : r ∈ rows)
    (h : Levels (plan r) (direction r.c.drift) a b c)
    (s : a < span r.c.drift) (t : b < a) (u : c < b) : False := by
  rcases List.mem_append.mp mem with old | new
  · exact Short2500.no_three old h s t u
  simp only [extra,Short2500Wide.more,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at new
  rcases new with (rfl | rfl) | rfl
  · exact (Nat.ne_of_lt s) (no_count_drop h)
  · exact Short2500.exclude (extra:=[]) (by decide +kernel) h s t u
  · exact Short2500.exclude (extra:=[]) (by decide +kernel) h s t u

theorem applied : test420.rule = Short2500Wide.LLRLRRLLRLLLLLL.entry.c.spelling :=
  by decide +kernel

/-- Supply the periods as well as the implication about them. -/
theorem spatial {r : Entry} (mem : r ∈ rows) :
    let v := r.c.drift
    let d := span v
    let g := direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Levels (plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) := by
  rcases List.mem_append.mp mem with old | new
  · exact Short2500.spatial old
  simp only [extra,Short2500Wide.more,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at new
  rcases new with (rfl | rfl) | rfl
  · let e := Short2500Wide.LLRLRRLLRLLLLLL.entry
    have disp : scale (-1,1) 420 = (plan e).v := by decide +kernel
    obtain ⟨a,b,c,pa,pb,pc,q⟩ := spectra disp
    have h := levels_iff.mpr q
    exact ⟨by decide +kernel,disp,ordered (plan e) disp,a,b,c,pa,pb,pc,h,q.chain disp,
      Or.inl (no_count_drop h)⟩
  · exact Short2500.spectrum_of_supported (extra:=[]) (by decide +kernel)
  · exact Short2500.spectrum_of_supported (extra:=[]) (by decide +kernel)

/-- Failure to find *any* successful lag after the first passing
rectangle is stronger than failure for a particular lag. -/
theorem extra_pass {r : Entry} (mem : r ∈ extra) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  simp only [extra,Short2500Wide.more,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl | rfl) | rfl
  · exact Short2500Wide.LLRLRRLLRLLLLLL.evidence.1.any_rectangle S
  · exact Short2500Wide.LRLRLRLRRRRRLLL.evidence.1.any_rectangle S
  · exact Ten.LLRRRLLRLRLLLRR.proved.any_rectangle S

theorem interrupted {r : Entry} (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result ∨
    r = Short2500.LLRLRLLLLRLRLR.result := by
  constructor
  · intro lost
    rcases List.mem_append.mp mem with prior | more
    · exact (Short2500.interrupted prior).mp lost
    · obtain ⟨s,lo,no⟩ := lost
      exact (no ((extra_pass more s).mpr lo)).elim
  · intro h
    have prior : r ∈ Short2500.rows := by
      rcases h with rfl | rfl | rfl
      · exact Short2500.three.1
      · exact Short2500.three.2.1
      · exact Short2500.three.2.2
    exact (Short2500.interrupted prior).mpr h

end AtlasFrontier.Sample403
