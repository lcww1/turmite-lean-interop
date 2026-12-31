import Short350
import Gap328

/-! Add the next interruption as a separate targeted example. The
prefix-selected 260 paths remain exactly those of Short350. -/
namespace AtlasFrontier.Sample264
open LastFailure Short16
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := Short350.rows ++ [Gap328.result]

theorem totals :
    unique rows ∧ count rows = ⟨264,25324333,252740,4589,4712,176,58,133,146,15⟩ ∧
    (rows.map fun r => r.c.delay).sum = 63787 ∧
    (rows.map Entry.wrap).sum = 104 ∧ (rows.map Entry.pairedCount).sum = 19 :=
  by decide +kernel

private theorem separate {r : Entry} (mem : r ∈ Short350.rows) : r ≠ Gap328.result := by
  have ok : (Short350.rows.all fun u => u.c.spelling != "LLRRRLLLLRRLL") = true := by
    decide +kernel
  intro eq
  subst r
  exact absurd (List.all_eq_true.mp ok _ mem) (by decide +kernel)

theorem passing {r : Entry} (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S ∧
      (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) ∧
      (r = Gap328.result → S < 508773 ∨ 509045 ≤ S) := by
  simp only [rows,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · rw [Short350.passing old]
    simp only [separate old,false_implies,and_true]
  · have diff := Ne.symm (separate Short350.gap_in_sample)
    simp only [diff, false_implies, true_and, forall_const]
    exact Gap328.passing S

theorem interrupted {r : Entry} (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result := by
  simp only [rows,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · rw [Short350.only_gap old,or_iff_left (separate old)]
  · refine iff_of_true ⟨508773,by decide +kernel,?_⟩ (Or.inr rfl)
    intro h
    have := (Gap328.passing 508773).mp h
    omega

theorem both :
    Short16.LLRRRLRLRRLLLR.result ∈ rows ∧ Gap328.result ∈ rows :=
  ⟨List.mem_append_left _ Short350.gap_in_sample,
   List.mem_append_right _ (List.mem_singleton_self _)⟩

end AtlasFrontier.Sample264
