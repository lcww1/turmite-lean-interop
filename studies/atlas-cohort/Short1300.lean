import Short1300.Flexible
import ShortMillion

/-! The 344 prefix-selected paths followed by the same four targeted
paths as in ShortMillion. Both interrupted paths retain their all-lag
classification at every starting time. -/
namespace AtlasFrontier.Short1300
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord ++ [Gap328.result]

theorem extended : unique rows ∧
    count rows = ⟨348,85200974,452734,7123,7280,232,73,179,197,18⟩ ∧
    (rows.map fun r => r.c.delay).sum = 109260 ∧
    (rows.map Entry.wrap).sum = 136 ∧ (rows.map Entry.pairedCount).sum = 21 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 19 ∧ rows.countP Entry.extra = 63 := by
  refine ⟨?_,by decide +kernel⟩
  unfold rows
  rw [List.append_assoc]
  exact unique_append combined.1 (by decide +kernel) (by decide +kernel)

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

/-- From position to first rectangle, thirty-nine waits exceed one least
position period. For fourteen of them neither constituent wait does. -/
theorem stages :
    (rows.all fun r => decide (wait r + r.c.delay = r.c.atBox - r.c.pos)) = true ∧
    (rows.countP fun r => decide (r.c.lag < wait r + r.c.delay)) = 39 ∧
    (rows.countP fun r => decide (r.c.lag < wait r)) = 7 ∧
    (rows.countP fun r => decide (r.c.lag < r.c.delay)) = 18 ∧
    (rows.countP fun r => decide (wait r ≤ r.c.lag ∧ r.c.delay ≤ r.c.lag ∧
       r.c.lag < wait r + r.c.delay)) = 14 ∧
    ((rows.filter fun r => decide (r.c.lag < wait r ∧ 1 < r.c.delay)).map
      fun r => (r.c.spelling,r.c.lag,wait r,r.c.delay)) = [("LLLLLRRLRRLR",110,114,8)] :=
  by decide +kernel

/-- The six cases in which *each* wait exceeds half the period. -/
theorem both_long :
    ((rows.filter fun r => decide (r.c.lag < 2 * wait r ∧ r.c.lag < 2 * r.c.delay)).map
      fun r => (r.c.spelling,wait r,r.c.delay,r.c.lag)) =
      [("LRLLRLRRLLLRRRL",200,305,204),("LRRLRLRLLLRRRRR",69,88,120),
       ("LLRLRLLLRLLLLLL",413,368,428),("LRLRRLRRRLRRR",223,121,234),
       ("LLLRLLRLLRRLRRRR",173,140,176),("LLRLRLLLRLRLRR",222,628,356)] :=
  by decide +kernel

/-- Exactly two paths have a minimum above four. These are minima
of the drift-class multiplicities over one least position period. -/
theorem visits :
    (rows.countP fun r => r.c.visits = 1) = 278 ∧
    (rows.countP fun r => r.c.visits = 2) = 55 ∧
    (rows.countP fun r => r.c.visits = 3) = 10 ∧
    (rows.countP fun r => r.c.visits = 4) = 3 ∧
    ((rows.filter fun r => decide (4 < r.c.visits)).map
      fun r => (r.c.spelling,r.c.visits,r.c.lag)) =
      [("LLLLLLLLLLLRL",10,676),("LLLLLRLLLLRLLLLL",5,2320)] :=
  by decide +kernel

/-- The six least periods exceeding 11,288. -/
theorem long_period :
    ((rows.filter fun r => decide (11288 < r.c.lag)).map fun r =>
      (r.c.spelling,r.c.lag,r.c.pos,r.c.pos+1,r.c.obs,r.c.atBox)) =
      [("LLLLLLLRRLLRLLL",54280,253714,253715,253715,253892),
       ("LLLLLLLRRRRRRRL",12144,529259,529260,529261,533287),
       ("LRLRLRLRRRRRRLLR",19680,645516,645517,645519,652010),
       ("LLLLLLRRLRRRRRLL",18996,712769,712770,712770,712783),
       ("LRLRLRLRRRRRRRLR",27528,1098998,1098999,1099006,1099360),
       ("LLLLLRRRRRRRLL",28224,1174492,1174493,1174838,1174838)] :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

theorem mem_rows : r ∈ rows ↔ r ∈ ShortMillion.rows ∨ r ∈ more := by
  simp only [rows,sample,ShortMillion.rows,List.mem_append]
  grind

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases mem_rows.mp mem with old | added
  · exact ShortMillion.balance old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact ShortMillion.interior old h
  exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  by_cases old : r ∈ ShortMillion.rows
  · exact ShortMillion.joint_wrap_iff old h
  constructor
  · intro yes
    exact (not_last ((mem_rows.mp mem).resolve_left old) h yes).elim
  · intro both
    apply (old _).elim
    simp only [ShortMillion.rows,List.map_append,List.mem_append]
    grind

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S ∧
      (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) ∧
      (r = Gap328.result → S < 508773 ∨ 509045 ≤ S) := by
  by_cases old : r ∈ ShortMillion.rows
  · exact ShortMillion.passing old S
  have a : r ≠ Short16.LLRRRLRLRRLLLR.result := fun eq => old (eq.symm ▸ ShortMillion.both.1)
  have b : r ≠ Gap328.result := fun eq => old (eq.symm ▸ ShortMillion.both.2)
  simp only [a,b,false_implies,and_true]
  exact permanent ((mem_rows.mp mem).resolve_left old) S

theorem interrupted (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result := by
  by_cases old : r ∈ ShortMillion.rows
  · exact ShortMillion.interrupted old
  constructor
  · rintro ⟨S,lo,no⟩
    exact (no ((permanent ((mem_rows.mp mem).resolve_left old) S).mpr lo)).elim
  · rintro (rfl | rfl)
    · exact (old ShortMillion.both.1).elim
    · exact (old ShortMillion.both.2).elim

theorem both :
    Short16.LLRRRLRLRRLLLR.result ∈ rows ∧ Gap328.result ∈ rows :=
  ⟨mem_rows.mpr (Or.inl ShortMillion.both.1),mem_rows.mpr (Or.inl ShortMillion.both.2)⟩

end AtlasFrontier.Short1300
