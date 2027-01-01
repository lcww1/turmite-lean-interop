import GainFinish.Chain
import GainFinish.Aligned
import GainFinish.Comparisons
import GainFinish.Passes
import GainFinish.Spectrum

/-! LLRRLLR from blank. First close the previously hypothetical late
tape and the independently checked approach. Then extract the exact
probe counts, two finite comparisons, and all four highway clocks. -/
namespace AtlasFrontier.GainFinish
open TurmiteInterop TurmiteInterop.SparseReplay
open GainTwentyFour.Columns
open GainThirtyTwo.Projection (view)
open GainTwentyFour (Permitted)
open GainSeventyTwo (path saved visits)
open LastFailure.LLRRLLR (band Arrival)
open LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem first_exit :
    (∀ i, i < 78026023 → grid0.Inside (path i)) ∧ path 78026023 = (200,85) ∧
    (walk w blank 78026023).heading = .east ∧ ¬ grid0.Inside (path 78026023) := by
  refine ⟨checked78026023.reaches.from_blank.2,?_⟩
  unfold path pos
  rw [show walk w blank 78026023 = decode grid0 at78026023 from
    checked78026023.reaches.from_blank.1]
  decide +kernel

theorem replay : Segment grid w initial at80669013 80669013 :=
  checked80669013.reaches

/-- A full tape comparison at the start of the original 147-move suffix. -/
theorem late : walk w blank 80668928 = decode GainOnly.pad.target GainOnly.late :=
  checked80668928.reaches.from_blank.1.trans aligned

theorem bridge : GainSeventyTwo.Bridge :=
  (GainSeventyTwo.replay.resume 5171456).symm.trans late

/-- The original 78,571,776-move obligation, stated in its four-bit encoding. -/
theorem original_bridge : GainOnly.Bridge := by
  have start := Continue.Padding.lift_segment (p := GainOnly.pad)
    GainOnly.LLRRLLR.replay GainOnly.transported
  exact (start.resume 78571776).symm.trans late

/-- The earlier terminal certificate now gives the complete entrance tape. -/
theorem terminal : walk w blank 80669075 = decode GainOnly.pad.target GainOnly.atClock := by
  change GainSixteen.Ray.state (80668928+147) = _
  rw [GainSixteen.Ray.join,show GainSixteen.Ray.state 80668928 = _ from late]
  exact GainOnly.terminal.destination

/-- Any earlier complete state can also be recovered from this tape. -/
theorem recover (t : Nat) (le : t ≤ 80669075) :
    rewind w (80669075-t) (decode GainOnly.pad.target GainOnly.atClock) = walk w blank t := by
  rw [← terminal]
  have h := rewind_walk (valid_blank w) t (80669075-t)
  rw [show t+(80669075-t) = 80669075 by omega] at h
  exact h

theorem approach : walk w blank 80669013 = GainTwentyFour.Supplied.proposed := by
  change GainSixteen.Ray.state (80668928+85) = _
  rw [GainSixteen.Ray.join,show GainSixteen.Ray.state 80668928 = _ from late]
  exact GainTwentyFour.Supplied.guarded.segment.destination

theorem representative (n : Fin 729) : Represents (walk w blank 80669013) n ↔ n = 364 :=
  representative_of approach n

/-- A second route, using just the guarded walk and the final 37 probes. -/
theorem partial_bridge : GainSeventyTwo.PartialBridge := checked80669013.approach

theorem masked : GainSeventyTwo.MaskedBridge := GainSeventyTwo.bridge_implies_masked bridge

theorem arrival : Arrival 80669075 := GainOnly.from_late late

theorem verified : Short62.Proved GainOnly.claim := GainOnly.verified original_bridge

theorem verified_by_probes : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainSeventyTwo.by_partial partial_bridge

theorem permitted_iff (n : Nat) : Permitted blank n ↔ n ≤ 80669013 := by
  have on : Permitted blank 80669013 := GainSeventyTwo.remaining.mp partial_bridge.1
  have off : allow (path 80669013) = false := by
    unfold path pos
    rw [replay.from_blank.1]
    decide +kernel
  exact guard_limit on off n

theorem stop (n : Nat) :
    (Permitted blank n ∧ (view (walk w blank n)).accepts = true) ↔ n = 80669013 := by
  have pass := partial_bridge.2
  rw [← GainSeventyTwo.approach_eq] at pass
  exact unique_stop (GainSeventyTwo.remaining.mp partial_bridge.1) pass n

theorem probes {i : Nat} (lt : i < 5171541) {z : Cell} (hz : z ∈ tests) :
    path (75497472+i) = z ↔ (i,z) ∈ touches := by
  rw [show path (75497472+i) = pos w saved i from
    congrArg State.cell (GainSeventyTwo.replay.resume i)]
  exact checked80669013.probes lt hz

theorem ranks {n : Nat} (le : n ≤ 80669013) {z : Cell} (hz : z ∈ tests) :
    Itinerary.rank path z n = counted n z := checked80669013.all_ranks le hz

theorem counts :
    (tests.map (fun z => Itinerary.rank path z 80669013)).sum = 231 ∧
    (tests.map (visits 5171456)).sum = 149 ∧
    (tests.map (visits 5171541)).sum = 194 ∧
    ∀ z ∈ stripe, visits 5171541 z = 3 := checked80669013.counts

/-- The local edge argument forces every fixed count at this budget. -/
theorem fixed_counts :
    (sample.map (visits 5171541)).sum = 176 ∧
    ∀ z ∈ sample, visits 5171541 z = GainSeventyTwo.prediction z :=
  GainSeventyTwo.fixed_counts partial_bridge (Nat.le_of_eq counts.2.2.1)

theorem stripe_departures {i : Nat} (lt : i < 80669013) {z : Cell} (hz : z ∈ stripe) :
    path i = z ↔ (i,z) ∈ passes := passes_iff checked80669013 lt hz

theorem stripe_total : (stripe.map (visits 5171541)).sum = 18 := by
  have eq := counts.2.2.1
  rw [tests,List.map_append,List.sum_append,fixed_counts.1] at eq
  omega

/-- Sixteen matching positions 1,176 moves apart. The common interval
contains fifteen matching poses, fourteen equal turns and no equal phases. -/
theorem parallel_passes {i : Nat} (lt : i < 18) :
    Parallel i (walk w blank (80667748+i)) (walk w blank (80668924+i)) :=
  of_decide_eq_true (around_sound (m := 80667748) (n := 80668924) (past := 3) (count := 18)
    checked80667751.reaches checked80668927.reaches (check := fun j a b => decide (Parallel j a b))
    (by decide +kernel) lt)

/-- Thirteen positions and twelve poses agree under a half-turn.
The matching poses prescribe eleven equal turns, then a mismatch. -/
theorem half_turn {i : Nat} (lt : i < 15) :
    HalfTurn i (walk w blank (80668999+i)) (walk w blank (80669011+i)) :=
  of_decide_eq_true (around_sound (m := 80668999) (n := 80669011) (past := 1) (count := 15)
    checked80669000.reaches checked80669012.reaches (check := fun j a b => decide (HalfTurn j a b))
    (by decide +kernel) lt)

open TurmiteLean.Highways TurmiteLean.Highways.Frontier

theorem rectangles (t p : Nat) (d : Cell) :
    LastFailure.Good band.word t p d ↔ 80669123 ≤ t ∧ Allowed 204 (-2,2) p d :=
  rectangles_of verified approach t p d

theorem clocks (t p : Nat) (d : Cell) (positive : 0 < p) :
    (Translation.Positions band.word d p t ↔ 80669024 ≤ t ∧ Allowed 204 (-2,2) p d) ∧
    (Translation.Poses band.word d p t ↔ 80669025 ≤ t ∧ Allowed 204 (-2,2) p d) ∧
    (Translation.Events band.word d p t ↔ 80669075 ≤ t ∧ Allowed 204 (-2,2) p d) ∧
    (LastFailure.Good band.word t p d ↔ 80669123 ≤ t ∧ Allowed 204 (-2,2) p d) :=
  ⟨verified.positions positive,verified.poses positive,verified.observations positive,
    rectangles t p d⟩

theorem turns (t p : Nat) (positive : 0 < p) :
    (∀ i, t ≤ i → relativeTurn band.word (i+p) = relativeTurn band.word i) ↔
    80669025 ≤ t ∧ 204 ∣ p := verified.turns positive

open LastFailure LastFailure.Edges Rectangle

/-- At the wrap the north edge grows. The dropped site stays inside. -/
theorem north_gain {U V A B : Panel} (u : Hull band.word 80669074 204 U)
    (v : Hull band.word 80669075 204 V) (a : Hull band.word 80669278 204 A)
    (b : Hull band.word 80669279 204 B) :
    (orbit band.word 80669074).cell = (-169,95) ∧ (orbit band.word 80669278).cell = (-171,97) ∧
    V.Inside (orbit band.word 80669074).cell ∧ ¬ U.Inside (orbit band.word 80669278).cell ∧
    A ≠ B ∧ joint band.word 204 80669278 A B = 0 ∧
    U = ⟨-177,90,9,7⟩ ∧ V = ⟨-177,90,9,8⟩ ∧
    A = ⟨-179,92,9,7⟩ ∧ B = ⟨-179,92,9,8⟩ :=
  GainOnly.north_gain (t := 80669074) arrival u v a b

end AtlasFrontier.GainFinish
