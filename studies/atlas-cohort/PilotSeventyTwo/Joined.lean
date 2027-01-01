import PilotSeventyTwo.Start
import PilotSeventyTwo.Footprints
import PilotSeventyTwo.SixtySix
import PilotSeventyTwo.SixtySeven
import PilotSeventyTwo.SixtyEight
import PilotSeventyTwo.SixtyNine
import PilotSeventyTwo.Seventy
import PilotSeventyTwo.SeventyOne
import PilotSeventyTwo.SeventyTwo

/-! The eight stages share full snapshots. Each enlargement follows
a proved first exit and preserves the entire state. -/
namespace AtlasFrontier.PilotSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned Hit hit_of base_exact noneYet Exact Fits slots grow allSides)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem sixtySix : Segment grid0 rule initial at69206016 69206016 :=
  sixtyFive.append leg69206016

theorem sixtySeven : Segment grid0 rule initial at70254592 70254592 :=
  sixtySix.append leg70254592

theorem sixtyEight : Segment grid0 rule initial at71303168 71303168 :=
  sixtySeven.append leg71303168

theorem sixtyNine : Segment grid0 rule initial at72351744 72351744 :=
  sixtyEight.append leg72351744

theorem first : Segment grid0 rule initial at72700147 72700147 :=
  sixtyNine.append leg72700147

theorem first_hit : Hit rule 72700147 (272,-29) .east :=
  hit_of first rfl rfl

theorem seventy : Segment grid1 rule initial at73400320 73400320 :=
  (Continue.Padding.lift_segment first move72700147).append leg73400320

theorem second : Segment grid1 rule initial at73676440 73676440 :=
  seventy.append leg73676440

theorem second_hit : Hit rule 73676440 (-88,272) .north :=
  hit_of second rfl rfl

theorem seventyOne : Segment grid2 rule initial at74448896 74448896 :=
  (Continue.Padding.lift_segment second move73676440).append leg74448896

theorem third : Segment grid2 rule initial at75281045 75281045 :=
  seventyOne.append leg75281045

theorem third_hit : Hit rule 75281045 (-289,80) .west :=
  hit_of third rfl rfl

theorem replay : Segment grid3 rule initial at75497472 75497472 :=
  (Continue.Padding.lift_segment third move75281045).append leg75497472

theorem first_profile : Exact rule grid0 noneYet 72700147 :=
  base_exact first.from_blank.2

theorem second_profile : Exact rule grid0 east 73676440 :=
  first_profile.advance .east (first_hit.edge rfl) second.from_blank.2

theorem third_profile : Exact rule grid0 north 75281045 :=
  second_profile.advance .north (second_hit.edge rfl) third.from_blank.2

theorem profile : Exact rule grid0 margins 75497472 :=
  third_profile.advance .west (third_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (p t) t) :
    637721 ≤ cost 16384 (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (allSides (r t)) t) :
    651824 ≤ cost 16384 (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht =>
    profile.symmetric_minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 75497472) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow grid0 (margins t)) :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),aligned_grow _⟩

end AtlasFrontier.PilotSeventyTwo
