import GainFinish.Eligibility

/-! Use both departure logs, splitting each rank once at the saved
checkpoint. An entry counts at the next prefix, never at its own time. -/
namespace AtlasFrontier.GainFinish
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open LLRRLLR GainTwentyFour.Columns
open GainTwentyFour (Permitted)
open GainSeventyTwo (tally saved visits path)
open GainThirtyTwo.Projection (view)
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] walk

theorem split_rank {x y : Nat → Cell} {k : Nat} (same : ∀ j, x (k+j) = y j)
    (z : Cell) (n : Nat) : rank x z (k+n) = rank x z k + rank y z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if z = x (k+n) then rank x z (k+n) + 1 else rank x z (k+n)) =
      rank x z k + (if z = y n then rank y z n + 1 else rank y z n)
    rw [same,ih]
    split <;> rfl

/-- The complete probe count at an arbitrary prefix up to the approach. -/
def counted (n : Nat) (z : Cell) :=
  tally GainSeventyTwo.LLRRLLR.touches (min n 75497472) z +
    tally touches (n-75497472) z

theorem counted_summary :
    (tests.map (counted 80669013)).sum = 231 ∧
    (tests.map (tally touches 5171456)).sum = 149 ∧
    (tests.map (tally touches 5171541)).sum = 194 ∧
    (stripe.all fun z => decide (tally touches 5171541 z = 3)) = true := by
  decide +kernel

/-- On any guarded walk, reaching a forbidden head site determines the
exact largest allowed prefix. The quantifier over departures is strict. -/
theorem guard_limit {x : Nat → Cell} {guard : Cell → Bool} {N : Nat}
    (prior : ∀ i, i < N → guard (x i) = true) (fails : guard (x N) = false) (n : Nat) :
    (∀ i, i < n → guard (x i) = true) ↔ n ≤ N := by
  refine ⟨?_,fun h i lt => prior i (by omega)⟩
  intro safe
  apply Nat.le_of_not_lt
  intro lt
  exact Bool.noConfusion ((safe N lt).symm.trans fails)

theorem unique_stop {s : State} {N : Nat} (prior : Permitted s N)
    (accept : (view (walk w s N)).accepts = true) (n : Nat) :
    (Permitted s n ∧ (view (walk w s n)).accepts = true) ↔ n = N := by
  have forbidden (k : Nat) (ok : (view (walk w s k)).accepts = true) :
      allow (pos w s k) = false := by
    have eq : GainTwentyFour.Probe.pose (walk w s k) = top := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    have head : pos w s k = (-169,100) := congrArg GainTwentyFour.Probe.Pose.cell eq
    rw [head]
    decide
  constructor
  · rintro ⟨safe,pass⟩
    exact Nat.le_antisymm ((guard_limit prior (forbidden _ accept) n).mp safe)
      ((guard_limit safe (forbidden _ pass) N).mp prior)
  rintro rfl
  exact ⟨prior,accept⟩

namespace LLRRLLR.Trail

variable (a : Trail grid 5171541 at80669013)
include a

theorem ranks {n : Nat} (le : n ≤ 5171541) {z : Cell} (hz : z ∈ tests) :
    visits n z = tally touches n z :=
  GainSeventyTwo.tally_rank unique.1 (fun _ lt => a.probes lt hz) le

theorem all_ranks {n : Nat} (le : n ≤ 80669013) {z : Cell} (hz : z ∈ tests) :
    rank path z n = counted n z := by
  unfold counted
  by_cases old : n ≤ 75497472
  · rw [Nat.min_eq_left old,Nat.sub_eq_zero_of_le old,GainSeventyTwo.ranks old hz,
      ← a.ranks (Nat.zero_le _) hz]
    rfl
  have join (j : Nat) : path (75497472+j) = pos w saved j :=
    congrArg State.cell (GainSeventyTwo.replay.resume j)
  rw [Nat.min_eq_right (by omega),← GainSeventyTwo.ranks (Nat.le_refl _) hz,
    ← a.ranks (by omega : n-75497472 ≤ 5171541) hz]
  exact (show rank path z n = rank path z (75497472+(n-75497472)) by
    rw [show 75497472+(n-75497472)=n by omega]).trans (split_rank join z _)

theorem counts :
    (tests.map (fun z => rank path z 80669013)).sum = 231 ∧
    (tests.map (visits 5171456)).sum = 149 ∧
    (tests.map (visits 5171541)).sum = 194 ∧
    ∀ z ∈ stripe, visits 5171541 z = 3 := by
  have whole : tests.map (fun z => rank path z 80669013) = tests.map (counted 80669013) :=
    List.map_congr_left fun _ hz => a.all_ranks (Nat.le_refl _) hz
  have same (n : Nat) (le : n ≤ 5171541) :
      tests.map (visits n) = tests.map (tally touches n) :=
    List.map_congr_left fun _ hz => a.ranks le hz
  rw [whole,same _ (by decide),same _ (by decide)]
  obtain ⟨all,first,both,extra⟩ := counted_summary
  refine ⟨all,first,both,?_⟩
  intro z hz
  rw [a.ranks (Nat.le_refl _) (List.mem_append_right sample hz)]
  exact of_decide_eq_true (List.all_eq_true.mp extra z hz)

theorem approach : GainSeventyTwo.PartialBridge := by
  refine ⟨a.guarded,?_⟩
  rw [← GainSeventyTwo.approach_eq]
  change (view (walk w blank (75497472+5171541))).accepts = true
  rw [a.reaches.from_blank.1]
  decide +kernel

end LLRRLLR.Trail
end AtlasFrontier.GainFinish
