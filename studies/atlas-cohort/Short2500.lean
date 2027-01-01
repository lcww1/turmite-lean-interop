import Short2500.Flexible
import Short2500.Profiles
import Short2000

/-! The 396 selected walks followed by four targeted examples. Each of
the three interrupted walks has an exact all-lag existence criterion. -/
namespace AtlasFrontier.Short2500
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord ++ [Gap328.result]

theorem extended : unique rows ∧
    count rows = ⟨400,178433150,522680,8344,8528,268,84,205,222,23⟩ ∧
    (rows.map fun r => r.c.delay).sum = 128802 ∧
    (rows.map Entry.wrap).sum = 160 ∧ (rows.map Entry.pairedCount).sum = 24 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 22 ∧ rows.countP Entry.extra = 76 := by
  refine ⟨?_,by decide +kernel⟩
  unfold rows
  rw [List.append_assoc]
  exact Short1300.unique_append combined.1 (by decide +kernel) (by decide +kernel)

/-- Add a list of typed entries after the 400, checking spelling disjointness. -/
theorem fresh_append (extra : List Entry) (ok : unique extra)
    (fresh : (rows.map fun r => r.c.spelling).all
      (fun x => !(extra.map fun r => r.c.spelling).contains x) = true) :
    unique (rows ++ extra) :=
  Short1300.unique_append extended.1 ok fresh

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

/-- From position to first rectangle, forty-eight waits exceed one least
position period. For eighteen of them neither constituent wait does. -/
theorem stages :
    (rows.all fun r => decide (wait r + r.c.delay = r.c.atBox - r.c.pos)) = true ∧
    (rows.countP fun r => decide (r.c.lag < wait r + r.c.delay)) = 48 ∧
    (rows.countP fun r => decide (r.c.lag < wait r)) = 7 ∧
    (rows.countP fun r => decide (r.c.lag < r.c.delay)) = 23 ∧
    (rows.countP fun r => decide (wait r ≤ r.c.lag ∧ r.c.delay ≤ r.c.lag ∧
       r.c.lag < wait r + r.c.delay)) = 18 ∧
    ((rows.filter fun r => decide (r.c.lag < wait r ∧ 1 < r.c.delay)).map
      fun r => (r.c.spelling,r.c.lag,wait r,r.c.delay)) = [("LLLLLRRLRRLR",110,114,8)] :=
  by decide +kernel

/-- The seven cases in which *each* wait exceeds half the period. -/
theorem both_long :
    ((rows.filter fun r => decide (r.c.lag < 2 * wait r ∧ r.c.lag < 2 * r.c.delay)).map
      fun r => (r.c.spelling,wait r,r.c.delay,r.c.lag)) =
      [("LRLLRLRRLLLRRRL",200,305,204),("LRRLRLRLLLRRRRR",69,88,120),
       ("LLRLRLLLRLLLLLL",413,368,428),("LRLRRLRRRLRRR",223,121,234),
       ("LLLRLLRLLRRLRRRR",173,140,176),("LLRLRLLLRLRLRR",222,628,356),
       ("LRLRLRRLLRLLRLLR",1200,1173,1234)] :=
  by decide +kernel

/-- Exactly two paths have a minimum above four. These are minima
of the drift-class multiplicities over one least position period. -/
theorem visits :
    (rows.countP fun r => r.c.visits = 1) = 311 ∧
    (rows.countP fun r => r.c.visits = 2) = 71 ∧
    (rows.countP fun r => r.c.visits = 3) = 12 ∧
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

theorem mem_rows : r ∈ rows ↔ r ∈ Short2000.rows ∨ r ∈ more := by
  simp only [rows,sample,Short2000.rows,List.mem_append]
  grind

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases mem_rows.mp mem with old | added
  · exact Short2000.balance old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short2000.interior old h
  exact (counted added h).2.2

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  by_cases old : r ∈ Short2000.rows
  · exact Short2000.joint_wrap_iff old h
  constructor
  · intro yes
    exact (not_last ((mem_rows.mp mem).resolve_left old) h yes).elim
  · intro both
    apply (old _).elim
    simp only [Short2000.rows,List.map_append,List.mem_append]
    grind

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S ∧
      (r = Short16.LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) ∧
      (r = Gap328.result → S < 508773 ∨ 509045 ≤ S) ∧
      (r = LLRLRLLLLRLRLR.result → S < 2261597 ∨ 2261729 ≤ S) := by
  by_cases old : r ∈ Short2000.rows
  · have diff : r ≠ LLRLRLLLLRLRLR.result := by
      intro eq
      have no : "LLRLRLLLLRLRLR" ∉ (Short2000.rows.map fun e => e.c.spelling) := by decide +kernel
      exact no (List.mem_map.mpr ⟨r,old,by rw [eq]; rfl⟩)
    simp only [diff,false_implies,and_true]
    exact Short2000.passing old S
  have a : r ≠ Short16.LLRRRLRLRRLLLR.result := fun eq => old (eq.symm ▸ Short2000.both.1)
  have b : r ≠ Gap328.result := fun eq => old (eq.symm ▸ Short2000.both.2)
  simp only [a,b,false_implies,true_and]
  exact new_pass ((mem_rows.mp mem).resolve_left old) S

theorem interrupted (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = Short16.LLRRRLRLRRLLLR.result ∨ r = Gap328.result ∨ r = LLRLRLLLLRLRLR.result := by
  constructor
  · rintro ⟨S,lo,no⟩
    apply Classical.byContradiction
    intro absent
    exact no ((passing mem S).mpr ⟨lo,fun a => (absent (Or.inl a)).elim,
      fun b => (absent (Or.inr (Or.inl b))).elim,fun c => (absent (Or.inr (Or.inr c))).elim⟩)
  · rintro (rfl | rfl | rfl)
    · exact (Short2000.interrupted Short2000.both.1).mpr (Or.inl rfl)
    · exact (Short2000.interrupted Short2000.both.2).mpr (Or.inr rfl)
    · exact ⟨2261597,by decide,fun h => (by decide :
        ¬ (2261511 ≤ 2261597 ∧ (2261597 < 2261597 ∨ 2261729 ≤ 2261597)))
          ((LLRLRLLLLRLRLR.passing _).mp h)⟩

theorem three :
    Short16.LLRRRLRLRRLLLR.result ∈ rows ∧ Gap328.result ∈ rows ∧ LLRLRLLLLRLRLR.result ∈ rows :=
  ⟨mem_rows.mpr (Or.inl Short2000.both.1),mem_rows.mpr (Or.inl Short2000.both.2),
    mem_rows.mpr (Or.inr (cases_of_mem.mpr (Or.inr rfl)))⟩

open TurmiteInterop TurmiteInterop.Itinerary Short1600.Spatial Short2000

theorem spatial_check : rows.all (supported [added]) = true ∧
    (rows.filter fun e => !Triple.small (Triple.span e.c.drift)).length = 26 ∧
    (rows.filter fun e => !Triple.small (Triple.span e.c.drift) && e.c.drift.1 == 0).length = 6 :=
  by decide +kernel

theorem spatial (mem : r ∈ rows) :
    let v := r.c.drift
    let d := Triple.span v
    let g := Triple.direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Triple.Levels (Triple.plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) :=
  spectrum_of_supported (List.all_eq_true.mp spatial_check.1 r mem)

theorem no_three {a b c : Nat} (mem : r ∈ rows)
    (h : Triple.Levels (Triple.plan r) (Triple.direction r.c.drift) a b c)
    (s : a < Triple.span r.c.drift) (t : b < a) (u : c < b) : False :=
  exclude (List.all_eq_true.mp spatial_check.1 r mem) h s t u

end AtlasFrontier.Short2500
