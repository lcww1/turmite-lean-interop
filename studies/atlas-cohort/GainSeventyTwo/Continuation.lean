import GainSeventyTwo.Layout
import GainSeventyTwo.Surcharge

/-! Translate the 37-probe acceptance test to visit counts based at
the new endpoint. The 31 fixed phases force at least 176 departures.
The six right-turn probes require at least two departures each. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop GainTwentyFour GainTwentyFour.Columns
open GainThirtyTwo.Projection (view accepted_iff)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000
attribute [local irreducible] walk

abbrev visits (n : Nat) := total saved n

theorem probe_start {z : Cell} (mem : z ∈ tests) : saved.symbols z = offset z := by
  have ok : tests.all (fun a => decide (saved.symbols a = offset a)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok z mem)

theorem update (valid : Valid w saved) {z : Cell} (mem : z ∈ tests) (n : Nat) :
    (walk w saved n).symbols z = (offset z + visits n z) % 7 := by
  change ink w saved n z = _
  rw [Itinerary.ink_rank (X := pos w saved) valid (fun _ _ => rfl),probe_start mem]
  rfl

theorem view_visits (valid : Valid w saved) (n : Nat) :
    (view (walk w saved n)).accepts = true ↔
      Probe.pose (walk w saved n) = top ∧
      (∀ z ∈ sample, visits n z % 7 = required z) ∧
      (∀ z ∈ stripe, right (visits n z % 7)) := by
  have small (z : Cell) : (walk w saved n).symbols z < 8 :=
    Nat.lt_trans (show (walk w saved n).symbols z < 7 from valid_walk valid n z) (by decide)
  have fixed (z : Cell) (mem : z ∈ sample) :
      (walk w saved n).symbols z = digit z ↔ visits n z % 7 = required z := by
    have bounds : sample.all (fun a => decide (offset a < 7 ∧ digit a < 7)) = true :=
      by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp bounds _ mem)
    rw [update valid (List.mem_append.mpr (Or.inl mem)),required]
    omega
  have free (z : Cell) (mem : z ∈ stripe) :
      (walk w saved n).symbols z = visits n z % 7 := by
    have clean : stripe.all (fun a => decide (offset a = 0)) = true := by decide +kernel
    rw [update valid (List.mem_append.mpr (Or.inr mem)),
      of_decide_eq_true (List.all_eq_true.mp clean _ mem),Nat.zero_add]
  simp only [GainThirtyTwo.Projection.Reading.accepts,Bool.and_eq_true,decide_eq_true_eq]
  simp only [view,accepted_iff small]
  apply and_congr Iff.rfl
  constructor <;> rintro ⟨digits,turns⟩
  · exact ⟨fun z mem => (fixed z mem).mp (digits z mem),
      fun z mem => free z mem ▸ turns z mem⟩
  exact ⟨fun z mem => (fixed z mem).mpr (digits z mem),
    fun z mem => (free z mem).symm ▸ turns z mem⟩

theorem moves_needed (valid : Valid w saved) {n : Nat}
    (guard : Permitted saved n) (ok : (view (walk w saved n)).accepts = true) :
    (∀ z ∈ sample, 0 < visits n z) ∧
    176 ≤ (sample.map (visits n)).sum ∧ 12 ≤ (stripe.map (visits n)).sum ∧
    188 ≤ (tests.map (visits n)).sum := by
  obtain ⟨pose,digits,turns⟩ := (view_visits valid n).mp ok
  have stop : (walk w saved n).cell = (-169,100) := congrArg Probe.Pose.cell pose
  have a : 176 ≤ (sample.map (visits n)).sum :=
    sample_moves valid rfl rfl stop guard digits (by decide +kernel)
  have b : 12 ≤ (stripe.map (visits n)).sum := by
    rw [show 12 = (stripe.map (fun _ => 2)).sum by decide]
    apply sum_lower
    intro z mem
    have h := turns z mem
    unfold Columns.right at h
    omega
  refine ⟨?_,a,b,?_⟩
  · intro z mem
    have positive := of_decide_eq_true (List.all_eq_true.mp tables.2.2.2 z mem)
    exact Nat.lt_of_lt_of_le positive (basic rfl stop guard digits mem)
  rw [tests,List.map_append,List.sum_append]
  omega


/-- Up to the forecast total all fixed counts are forced, irrespective
of how many right-turn probes have phase two or phase three. -/
theorem near_minimum (valid : Valid w saved) {n : Nat}
    (guard : Permitted saved n) (ok : (view (walk w saved n)).accepts = true)
    (cap : (tests.map (visits n)).sum ≤ 194) :
    (sample.map (visits n)).sum = 176 ∧ ∀ z ∈ sample, visits n z = prediction z := by
  obtain ⟨pose,digits,_⟩ := (view_visits valid n).mp ok
  have stop : (walk w saved n).cell = (-169,100) := congrArg Probe.Pose.cell pose
  have right := (moves_needed valid guard ok).2.2.1
  rw [tests,List.map_append,List.sum_append] at cap
  apply rigid valid rfl rfl stop guard digits (by decide +kernel)
  change (sample.map (visits n)).sum < 183
  omega

end AtlasFrontier.GainSeventyTwo
