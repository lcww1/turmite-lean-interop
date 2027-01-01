import PilotThirtyTwo.East
import PilotThirtyTwo.Aligned
import PilotThirtyTwo.TwentySeven
import PilotThirtyTwo.TwentyEight
import PilotThirtyTwo.TwentyNine
import PilotThirtyTwo.Thirty
import PilotThirtyTwo.ThirtyOne
import PilotThirtyTwo.ThirtyTwo

/-! Compose all eight stages and transfer the five first exits to a
necessary and sufficient test for every intermediate prefix. -/
namespace AtlasFrontier.PilotThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned Hit hit_of Exact Fits slots grow allSides)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem second : Segment grid1 rule initial at27300928 27300928 :=
  twentySix.append leg27300928

theorem second_hit : Hit rule 27300928 (8,192) .north :=
  hit_of second rfl rfl

theorem twentySeven : Segment grid2 rule initial at28311552 28311552 :=
  (Continue.Padding.lift_segment second move27300928).append leg28311552

theorem third : Segment grid2 rule initial at28522757 28522757 :=
  twentySeven.append leg28522757

theorem third_hit : Hit rule 28522757 (-209,80) .west :=
  hit_of third rfl rfl

theorem twentyEight : Segment grid3 rule initial at29360128 29360128 :=
  (Continue.Padding.lift_segment third move28522757).append leg29360128

theorem twentyNine : Segment grid3 rule initial at30408704 30408704 :=
  twentyEight.append leg30408704

theorem fourth : Segment grid3 rule initial at31241946 31241946 :=
  twentyNine.append leg31241946

theorem fourth_hit : Hit rule 31241946 (25,-209) .south :=
  hit_of fourth rfl rfl

theorem thirty : Segment grid4 rule initial at31457280 31457280 :=
  (Continue.Padding.lift_segment fourth move31241946).append leg31457280

theorem thirtyOne : Segment grid4 rule initial at32505856 32505856 :=
  thirty.append leg32505856

theorem fifth : Segment grid4 rule initial at32973459 32973459 :=
  thirtyOne.append leg32973459

theorem fifth_hit : Hit rule 32973459 (208,-37) .east :=
  hit_of fifth rfl rfl

theorem replay : Segment grid5 rule initial at33554432 33554432 :=
  (Continue.Padding.lift_segment fifth move32973459).append leg33554432

theorem profile : Exact rule grid0 margins 33554432 := by
  have a : Exact rule grid0 east 27300928 :=
    first_profile.advance .east (first_hit.edge rfl) second.from_blank.2
  have b : Exact rule grid0 north 28522757 :=
    a.advance .north (second_hit.edge rfl) third.from_blank.2
  have c : Exact rule grid0 west 31241946 :=
    b.advance .west (third_hit.edge rfl) fourth.from_blank.2
  have d : Exact rule grid0 south 32973459 :=
    c.advance .south (fourth_hit.edge rfl) fifth.from_blank.2
  exact d.advance .east (fifth_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints, Fits rule grid0 (p t) t) :
    352496 ≤ cost (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints, Fits rule grid0 (allSides (r t)) t) :
    364592 ≤ cost (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht => profile.symmetric_minimum (endpoint ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 33554432) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow grid0 (margins t)) :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),aligned_grow _⟩

end AtlasFrontier.PilotThirtyTwo
