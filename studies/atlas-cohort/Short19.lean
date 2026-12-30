import Short19.Flexible
import Short18

/-! The 234 prefix-selected paths followed by the same three targeted
paths as in Short18. All rectangle times here are first successes. -/
namespace AtlasFrontier.Short19
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord

theorem extended : unique rows ∧
    count rows = ⟨237,17008466,178714,4064,4177,158,52,121,129,14⟩ ∧
    (rows.map fun r => r.c.delay).sum = 56421 ∧
    (rows.map Entry.wrap).sum = 95 ∧ (rows.map Entry.pairedCount).sum = 18 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 16 ∧ rows.countP Entry.extra = 43 :=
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

/-- From position to first rectangle, thirty-two waits exceed one least
position period. For twelve of them neither constituent wait does. -/
theorem stages :
    (rows.all fun r => decide (wait r + r.c.delay = r.c.atBox - r.c.pos)) = true ∧
    (rows.countP fun r => decide (r.c.lag < wait r + r.c.delay)) = 32 ∧
    (rows.countP fun r => decide (r.c.lag < wait r)) = 6 ∧
    (rows.countP fun r => decide (r.c.lag < r.c.delay)) = 14 ∧
    (rows.countP fun r => decide (wait r ≤ r.c.lag ∧ r.c.delay ≤ r.c.lag ∧
       r.c.lag < wait r + r.c.delay)) = 12 ∧
    (rows.all fun r => decide (r.c.lag < wait r → r.c.delay ≤ 1)) = true :=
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
    (rows.countP fun r => r.c.visits = 1) = 195 ∧
    (rows.countP fun r => r.c.visits = 2) = 34 ∧
    (rows.countP fun r => r.c.visits = 3) = 4 ∧
    (rows.countP fun r => r.c.visits = 4) = 3 ∧
    ((rows.filter fun r => decide (4 < r.c.visits)).map
      fun r => (r.c.spelling,r.c.visits,r.c.lag)) = [("LLLLLLLLLLLRL",10,676)] :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

theorem mem_rows : r ∈ rows ↔ r ∈ Short18.rows ∨ r ∈ more := by
  simp only [rows,sample,Short18.rows,List.mem_append]
  grind

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases mem_rows.mp mem with old | added
  · exact Short18.balance old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short18.interior old h
  exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  by_cases old : r ∈ Short18.rows
  · exact Short18.joint_wrap_iff old h
  have added := (mem_rows.mp mem).resolve_left old
  constructor
  · intro yes
    have pos := r.positive
    have no := (counted added h).2.2.2 (r.c.lag-1) (by omega)
    rw [show r.c.lag-1+1 = r.c.lag by omega] at no
    exact (no yes).elim
  · intro both
    apply (old _).elim
    unfold Short18.rows
    rw [List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ both)

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔
      r.c.atBox ≤ S ∧ (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) := by
  rcases mem_rows.mp mem with old | added
  · exact Short18.passing old S
  exact Short16.Included.passes (Or.inr (stable added)) S

theorem only_gap (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result := by
  rcases mem_rows.mp mem with old | added
  · exact Short18.only_gap old
  constructor
  · rintro ⟨S,lo,no⟩
    exact (no ((permanent added S).mpr lo)).elim
  · obtain ⟨u,rfl⟩ := stable added
    exact fun eq => (Short16.distinct u eq).elim

theorem gap_in_sample : Short16.LLRRRLRLRRLLLR.result ∈ rows :=
  mem_rows.mpr (Or.inl Short18.gap_in_sample)

end AtlasFrontier.Short19
