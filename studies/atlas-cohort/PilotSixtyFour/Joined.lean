import PilotSixtyFour.South
import PilotSixtyFour.Footprints
import PilotSixtyFour.FiftyEight
import PilotSixtyFour.FiftyNine
import PilotSixtyFour.Sixty
import PilotSixtyFour.SixtyOne
import PilotSixtyFour.SixtyTwo
import PilotSixtyFour.SixtyThree
import PilotSixtyFour.SixtyFour

/-! The eight stages share full snapshots. Each enlargement follows
a proved first exit and preserves the entire state. -/
namespace AtlasFrontier.PilotSixtyFour
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned Hit hit_of Exact Fits slots grow allSides)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem fiftyEight : Segment grid1 rule initial at60817408 60817408 :=
  fiftySeven.append leg60817408

theorem fiftyNine : Segment grid1 rule initial at61865984 61865984 :=
  fiftyEight.append leg61865984

theorem second : Segment grid1 rule initial at62894485 62894485 :=
  fiftyNine.append leg62894485

theorem second_hit : Hit rule 62894485 (-273,60) .west :=
  hit_of second rfl rfl

theorem sixty : Segment grid2 rule initial at62914560 62914560 :=
  (Continue.Padding.lift_segment second move62894485).append leg62914560

theorem third : Segment grid2 rule initial at63229020 63229020 :=
  sixty.append leg63229020

theorem third_hit : Hit rule 63229020 (-114,256) .north :=
  hit_of third rfl rfl

theorem sixtyOne : Segment grid3 rule initial at63963136 63963136 :=
  (Continue.Padding.lift_segment third move63229020).append leg63963136

theorem sixtyTwo : Segment grid3 rule initial at65011712 65011712 :=
  sixtyOne.append leg65011712

theorem sixtyThree : Segment grid3 rule initial at66060288 66060288 :=
  sixtyTwo.append leg66060288

theorem replay : Segment grid3 rule initial at67108864 67108864 :=
  sixtyThree.append leg67108864

theorem second_profile : Exact rule grid0 south 62894485 :=
  first_profile.advance .south (first_hit.edge rfl) second.from_blank.2

theorem third_profile : Exact rule grid0 west 63229020 :=
  second_profile.advance .west (second_hit.edge rfl) third.from_blank.2

theorem profile : Exact rule grid0 margins 67108864 :=
  third_profile.advance .north (third_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (p t) t) :
    607375 ≤ cost 16384 (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (allSides (r t)) t) :
    638772 ≤ cost 16384 (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht =>
    profile.symmetric_minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 67108864) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow grid0 (margins t)) :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),aligned_grow _⟩

end AtlasFrontier.PilotSixtyFour
