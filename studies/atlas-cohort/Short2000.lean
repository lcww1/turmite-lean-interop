import Short2000.Flexible
import Short2000.SampleBound
import Short1600

/-! The 381 prefix-selected paths followed by the same four targeted
paths as in Short1600. Both interrupted paths retain their all-lag
classification at every starting time. -/
namespace AtlasFrontier.Short2000
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord ++ [Gap328.result]

theorem extended : unique rows ∧
    count rows = ⟨385,144522945,507464,8040,8217,256,82,194,214,22⟩ ∧
    (rows.map fun r => r.c.delay).sum = 123305 ∧
    (rows.map Entry.wrap).sum = 154 ∧ (rows.map Entry.pairedCount).sum = 23 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 21 ∧ rows.countP Entry.extra = 72 := by
  refine ⟨?_,by decide +kernel⟩
  unfold rows
  rw [List.append_assoc]
  exact Short1300.unique_append combined.1 (by decide +kernel) (by decide +kernel)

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

/-- From position to first rectangle, forty-six waits exceed one least
position period. For seventeen of them neither constituent wait does. -/
theorem stages :
    (rows.all fun r => decide (wait r + r.c.delay = r.c.atBox - r.c.pos)) = true ∧
    (rows.countP fun r => decide (r.c.lag < wait r + r.c.delay)) = 46 ∧
    (rows.countP fun r => decide (r.c.lag < wait r)) = 7 ∧
    (rows.countP fun r => decide (r.c.lag < r.c.delay)) = 22 ∧
    (rows.countP fun r => decide (wait r ≤ r.c.lag ∧ r.c.delay ≤ r.c.lag ∧
       r.c.lag < wait r + r.c.delay)) = 17 ∧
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
    (rows.countP fun r => r.c.visits = 1) = 301 ∧
    (rows.countP fun r => r.c.visits = 2) = 67 ∧
    (rows.countP fun r => r.c.visits = 3) = 11 ∧
    (rows.countP fun r => r.c.visits = 4) = 4 ∧
    ((rows.filter fun r => decide (4 < r.c.visits)).map
      fun r => (r.c.spelling,r.c.visits,r.c.lag)) =
      [("LLLLLLLLLLLRL",10,676),("LLLLLRLLLLRLLLLL",5,2320)] :=
  by decide +kernel

/-- The seven least periods exceeding 11,288. -/
theorem long_period :
    ((rows.filter fun r => decide (11288 < r.c.lag)).map fun r =>
      (r.c.spelling,r.c.lag,r.c.pos,r.c.pos+1,r.c.obs,r.c.atBox)) =
      [("LLLLLLLRRLLRLLL",54280,253714,253715,253715,253892),
       ("LLLLLLLRRRRRRRL",12144,529259,529260,529261,533287),
       ("LRLRLRLRRRRRRLLR",19680,645516,645517,645519,652010),
       ("LLLLLLRRLRRRRRLL",18996,712769,712770,712770,712783),
       ("LRLRLRLRRRRRRRLR",27528,1098998,1098999,1099006,1099360),
       ("LLLLLRRRRRRRLL",28224,1174492,1174493,1174838,1174838),
       ("LLRLRLLLLRLRLRRL",24444,1506323,1506324,1506327,1506327)] :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

theorem mem_rows : r ∈ rows ↔ r ∈ Short1600.rows ∨ r ∈ more := by
  simp only [rows,sample,Short1600.rows,List.mem_append]
  grind

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases mem_rows.mp mem with old | added
  · exact Short1600.balance old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short1600.interior old h
  exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  by_cases old : r ∈ Short1600.rows
  · exact Short1600.joint_wrap_iff old h
  constructor
  · intro yes
    exact (not_last ((mem_rows.mp mem).resolve_left old) h yes).elim
  · intro both
    apply (old _).elim
    simp only [Short1600.rows,List.map_append,List.mem_append]
    grind

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S ∧
      (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) ∧
      (r = Gap328.result → S < 508773 ∨ 509045 ≤ S) := by
  by_cases old : r ∈ Short1600.rows
  · exact Short1600.passing old S
  have a : r ≠ Short16.LLRRRLRLRRLLLR.result := fun eq => old (eq.symm ▸ Short1600.both.1)
  have b : r ≠ Gap328.result := fun eq => old (eq.symm ▸ Short1600.both.2)
  simp only [a,b,false_implies,and_true]
  exact permanent ((mem_rows.mp mem).resolve_left old) S

theorem interrupted (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result := by
  by_cases old : r ∈ Short1600.rows
  · exact Short1600.interrupted old
  constructor
  · rintro ⟨S,lo,no⟩
    exact (no ((permanent ((mem_rows.mp mem).resolve_left old) S).mpr lo)).elim
  · rintro (rfl | rfl)
    · exact (old Short1600.both.1).elim
    · exact (old Short1600.both.2).elim

theorem both :
    Short16.LLRRRLRLRRLLLR.result ∈ rows ∧ Gap328.result ∈ rows :=
  ⟨mem_rows.mpr (Or.inl Short1600.both.1),mem_rows.mpr (Or.inl Short1600.both.2)⟩

open TurmiteInterop TurmiteInterop.Itinerary Short1600.Spatial

/-- The 25 cases that require more than the divisor test include six
vertical walks. All comparisons use the actual words and displacements. -/
theorem spatial_check : rows.all Triple.test = true ∧
    (rows.filter fun e => !Triple.small (Triple.span e.c.drift)).length = 25 ∧
    (rows.filter fun e => !Triple.small (Triple.span e.c.drift) && e.c.drift.1 == 0).length = 6 :=
  by decide +kernel

/-- No walk in the sample has three strict spatial reductions. -/
theorem spatial (mem : r ∈ rows) :
    let v := r.c.drift
    let d := Triple.span v
    let g := Triple.direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Triple.Levels (Triple.plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) :=
  Triple.screen_sound r (List.all_eq_true.mp spatial_check.1 r mem)

theorem no_three {a b c : Nat} (mem : r ∈ rows)
    (h : Triple.Levels (Triple.plan r) (Triple.direction r.c.drift) a b c)
    (s : a < Triple.span r.c.drift) (t : b < a) (u : c < b) : False :=
  Triple.no_three r (List.all_eq_true.mp spatial_check.1 r mem) (Triple.levels_iff.mp h) s t u

end AtlasFrontier.Short2000
