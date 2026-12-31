import Short508.Flexible
import Sample264

/-! The 285 prefix-selected paths followed by the same four targeted
paths as in Sample264. Both interrupted paths retain their all-lag
classification at every starting time. -/
namespace AtlasFrontier.Short508
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord ++ [Gap328.result]

theorem extended : unique rows ∧
    count rows = ⟨289,36066598,279130,5034,5169,190,64,144,160,15⟩ ∧
    (rows.map fun r => r.c.delay).sum = 66933 ∧
    (rows.map Entry.wrap).sum = 114 ∧ (rows.map Entry.pairedCount).sum = 21 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 19 ∧ rows.countP Entry.extra = 50 :=
  by decide +kernel

/-- The time from first positional translation to first observational translation. -/
def wait (r : Entry) := r.c.obs - r.c.pos

/-- Maxima over the listed sample. Each maximum occurs once. -/
theorem extrema :
    (rows.all fun r => decide (1 ≤ wait r ∧ wait r ≤ 1428 ∧ r.c.delay ≤ 8418)) = true ∧
    ((rows.filter fun r => wait r == 1428).map fun r => (r.c.spelling,r.c.delay)) =
      [("LLRRLRRRLLLRRL",13)] ∧
    ((rows.filter fun r => r.c.delay == 8418).map fun r => (r.c.spelling,wait r)) =
      [("LLRRRLRRRLRLLLL",1)] :=
  by decide +kernel

/-- From position to first rectangle, thirty-six waits exceed one least
position period. For fourteen of them neither constituent wait does. -/
theorem stages :
    (rows.all fun r => decide (wait r + r.c.delay = r.c.atBox - r.c.pos)) = true ∧
    (rows.countP fun r => decide (r.c.lag < wait r + r.c.delay)) = 36 ∧
    (rows.countP fun r => decide (r.c.lag < wait r)) = 7 ∧
    (rows.countP fun r => decide (r.c.lag < r.c.delay)) = 15 ∧
    (rows.countP fun r => decide (wait r ≤ r.c.lag ∧ r.c.delay ≤ r.c.lag ∧
       r.c.lag < wait r + r.c.delay)) = 14 ∧
    ((rows.filter fun r => decide (r.c.lag < wait r ∧ 1 < r.c.delay)).map
      fun r => (r.c.spelling,r.c.lag,wait r,r.c.delay)) = [("LLLLLRRLRRLR",110,114,8)] :=
  by decide +kernel

/-- The five cases in which *each* wait exceeds half the period. -/
theorem both_long :
    ((rows.filter fun r => decide (r.c.lag < 2 * wait r ∧ r.c.lag < 2 * r.c.delay)).map
      fun r => (r.c.spelling,wait r,r.c.delay,r.c.lag)) =
      [("LRLLRLRRLLLRRRL",200,305,204),("LRRLRLRLLLRRRRR",69,88,120),
       ("LLRLRLLLRLLLLLL",413,368,428),("LRLRRLRRRLRRR",223,121,234),
       ("LLLRLLRLLRRLRRRR",173,140,176)] :=
  by decide +kernel

/-- Exactly two paths have a minimum above four. These are minima
of the drift-class multiplicities over one least position period. -/
theorem visits :
    (rows.countP fun r => r.c.visits = 1) = 234 ∧
    (rows.countP fun r => r.c.visits = 2) = 44 ∧
    (rows.countP fun r => r.c.visits = 3) = 6 ∧
    (rows.countP fun r => r.c.visits = 4) = 3 ∧
    ((rows.filter fun r => decide (4 < r.c.visits)).map
      fun r => (r.c.spelling,r.c.visits,r.c.lag)) =
      [("LLLLLLLLLLLRL",10,676),("LLLLLRLLLLRLLLLL",5,2320)] :=
  by decide +kernel

/-- The longest period is still the only one above 11,288. -/
theorem long_period :
    ((rows.filter fun r => decide (11288 < r.c.lag)).map fun r =>
      (r.c.spelling,r.c.lag,r.c.pos,r.c.pos+1,r.c.obs,r.c.atBox)) =
      [("LLLLLLLRRLLRLLL",54280,253714,253715,253715,253892)] :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

theorem mem_rows : r ∈ rows ↔ r ∈ Sample264.rows ∨ r ∈ more := by
  simp only [rows,sample,Sample264.rows,Short350.rows,List.mem_append]
  grind

private theorem gap_count (eq : r = Gap328.result) :
    r.c.boxes = r.c.cap ∧ r.wrap = 0 ∧ r.pairedCount = 0 := by
  subst r;decide +kernel

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases mem_rows.mp mem with old | added
  · rcases List.mem_append.mp old with prior | gap
    · exact Short350.balance prior h
    obtain ⟨a,b,c⟩ := gap_count (List.mem_singleton.mp gap)
    have := r.accounting h
    omega
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short350.interior old h
  exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  by_cases old : r ∈ Short350.rows
  · exact Short350.joint_wrap_iff old h
  constructor
  · intro yes
    rcases mem_rows.mp mem with previous | added
    · have gap := (List.mem_append.mp previous).resolve_left old
      have zero := (gap_count (List.mem_singleton.mp gap)).2.2
      have pos := r.positive
      have last : r.c.lag-1+1 = r.c.lag := by omega
      have full : doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1+1) = 0 := by
        rw [last,(balance mem h).2,zero]
      rw [doubles,last,yes] at full
      omega
    exact (not_last added h yes).elim
  · intro both
    apply (old _).elim
    unfold Short350.rows
    rw [List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ both)

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S ∧
      (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) ∧
      (r = Gap328.result → S < 508773 ∨ 509045 ≤ S) := by
  by_cases old : r ∈ Sample264.rows
  · exact Sample264.passing old S
  have a : r ≠ Short16.LLRRRLRLRRLLLR.result := fun eq => old (eq.symm ▸ Sample264.both.1)
  have b : r ≠ Gap328.result := fun eq => old (eq.symm ▸ Sample264.both.2)
  simp only [a,b,false_implies,and_true]
  exact permanent ((mem_rows.mp mem).resolve_left old) S

theorem interrupted (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result := by
  by_cases old : r ∈ Sample264.rows
  · exact Sample264.interrupted old
  constructor
  · rintro ⟨S,lo,no⟩
    exact (no ((permanent ((mem_rows.mp mem).resolve_left old) S).mpr lo)).elim
  · rintro (rfl | rfl)
    · exact (old Sample264.both.1).elim
    · exact (old Sample264.both.2).elim

theorem both :
    Short16.LLRRRLRLRRLLLR.result ∈ rows ∧ Gap328.result ∈ rows :=
  ⟨mem_rows.mpr (Or.inl Sample264.both.1),mem_rows.mpr (Or.inl Sample264.both.2)⟩

end AtlasFrontier.Short508
