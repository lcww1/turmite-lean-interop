import Short350.Flexible
import Short19

/-! The 260 prefix-selected paths followed by the same three targeted
paths as in Short19. All rectangle times here are first successes. -/
namespace AtlasFrontier.Short350
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord

theorem extended : unique rows ∧
    count rows = ⟨263,24815604,252412,4580,4703,176,58,133,145,15⟩ ∧
    (rows.map fun r => r.c.delay).sum = 63465 ∧
    (rows.map Entry.wrap).sum = 104 ∧ (rows.map Entry.pairedCount).sum = 19 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 17 ∧ rows.countP Entry.extra = 46 :=
  by decide +kernel

/-- The time from first positional translation to first observational translation. -/
def wait (r : Entry) := r.c.obs - r.c.pos

/-- Maxima over the listed sample. Each extremum occurs once and
coincides with the smallest possible value of the other wait. -/
theorem extrema :
    (rows.all fun r => decide (1 ≤ wait r ∧ wait r ≤ 1179 ∧ r.c.delay ≤ 8418)) = true ∧
    ((rows.filter fun r => wait r == 1179).map fun r => (r.c.spelling,r.c.delay)) =
      [("LLLLLLLRRLLRRRL",0)] ∧
    ((rows.filter fun r => r.c.delay == 8418).map fun r => (r.c.spelling,wait r)) =
      [("LLRRRLRRRLRLLLL",1)] :=
  by decide +kernel

/-- From position to first rectangle, thirty-four waits exceed one least
position period. For twelve of them neither constituent wait does. -/
theorem stages :
    (rows.all fun r => decide (wait r + r.c.delay = r.c.atBox - r.c.pos)) = true ∧
    (rows.countP fun r => decide (r.c.lag < wait r + r.c.delay)) = 34 ∧
    (rows.countP fun r => decide (r.c.lag < wait r)) = 7 ∧
    (rows.countP fun r => decide (r.c.lag < r.c.delay)) = 15 ∧
    (rows.countP fun r => decide (wait r ≤ r.c.lag ∧ r.c.delay ≤ r.c.lag ∧
       r.c.lag < wait r + r.c.delay)) = 12 ∧
    ((rows.filter fun r => decide (r.c.lag < wait r ∧ 1 < r.c.delay)).map
      fun r => (r.c.spelling,r.c.lag,wait r,r.c.delay)) = [("LLLLLRRLRRLR",110,114,8)] :=
  by decide +kernel

/-- The three cases in which *each* wait exceeds half the period. -/
theorem both_long :
    ((rows.filter fun r => decide (r.c.lag < 2 * wait r ∧ r.c.lag < 2 * r.c.delay)).map
      fun r => (r.c.spelling,wait r,r.c.delay,r.c.lag)) =
      [("LRLLRLRRLLLRRRL",200,305,204),("LRRLRLRLLLRRRRR",69,88,120),
       ("LLRLRLLLRLLLLLL",413,368,428)] :=
  by decide +kernel

/-- The 676-move word is the only path in the expanded sample with
a minimum above four. These are counts of the initial entries of
the theorem, before any choice of a replacement background. -/
theorem visits :
    (rows.countP fun r => r.c.visits = 1) = 216 ∧
    (rows.countP fun r => r.c.visits = 2) = 37 ∧
    (rows.countP fun r => r.c.visits = 3) = 6 ∧
    (rows.countP fun r => r.c.visits = 4) = 3 ∧
    ((rows.filter fun r => decide (4 < r.c.visits)).map
      fun r => (r.c.spelling,r.c.visits,r.c.lag)) = [("LLLLLLLLLLLRL",10,676)] :=
  by decide +kernel

/-- All periods above the previous maximum, with their four clocks. -/
theorem long_period :
    ((rows.filter fun r => decide (11288 < r.c.lag)).map fun r =>
      (r.c.spelling,r.c.lag,r.c.pos,r.c.pos+1,r.c.obs,r.c.atBox)) =
      [("LLLLLLLRRLLRLLL",54280,253714,253715,253715,253892)] :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

theorem mem_rows : r ∈ rows ↔ r ∈ Short19.rows ∨ r ∈ more := by
  simp only [rows,sample,Short19.rows,List.mem_append]
  grind

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases mem_rows.mp mem with old | added
  · exact Short19.balance old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short19.interior old h
  exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  by_cases old : r ∈ Short19.rows
  · exact Short19.joint_wrap_iff old h
  have added := (mem_rows.mp mem).resolve_left old
  constructor
  · exact fun yes => (not_last added h yes).elim
  · intro both
    apply (old _).elim
    unfold Short19.rows
    rw [List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ both)

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔
      r.c.atBox ≤ S ∧ (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) := by
  rcases mem_rows.mp mem with old | added
  · exact Short19.passing old S
  exact Short16.Included.passes (Or.inr (stable added)) S

theorem only_gap (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result := by
  rcases mem_rows.mp mem with old | added
  · exact Short19.only_gap old
  constructor
  · rintro ⟨S,lo,no⟩
    exact (no ((permanent added S).mpr lo)).elim
  · obtain ⟨u,rfl⟩ := stable added
    exact fun eq => (Short16.distinct u eq).elim

theorem gap_in_sample : Short16.LLRRRLRLRRLLLR.result ∈ rows :=
  mem_rows.mpr (Or.inl Short19.gap_in_sample)

end AtlasFrontier.Short350
