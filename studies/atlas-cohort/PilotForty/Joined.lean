import PilotForty.West
import PilotForty.Footprints
import PilotForty.ThirtyFour
import PilotForty.ThirtyFive
import PilotForty.ThirtySix
import PilotForty.ThirtySeven
import PilotForty.ThirtyEight
import PilotForty.ThirtyNine
import PilotForty.Forty

/-! Compose the eight stages and use all five exit witnesses to obtain
a sharp four-sided margin test for every intermediate prefix. -/
namespace AtlasFrontier.PilotForty
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned Hit hit_of Exact Fits slots grow allSides)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem second : Segment grid1 rule initial at34893276 34893276 :=
  thirtyThree.append leg34893276

theorem second_hit : Hit rule 34893276 (26,208) .north :=
  hit_of second rfl rfl

theorem thirtyFour : Segment grid2 rule initial at35651584 35651584 :=
  (Continue.Padding.lift_segment second move34893276).append leg35651584

theorem third : Segment grid2 rule initial at36100430 36100430 :=
  thirtyFour.append leg36100430

theorem third_hit : Hit rule 36100430 (63,-225) .south :=
  hit_of third rfl rfl

theorem thirtyFive : Segment grid3 rule initial at36700160 36700160 :=
  (Continue.Padding.lift_segment third move36100430).append leg36700160

theorem fourth : Segment grid3 rule initial at37128923 37128923 :=
  thirtyFive.append leg37128923

theorem fourth_hit : Hit rule 37128923 (224,-87) .east :=
  hit_of fourth rfl rfl

theorem thirtySix : Segment grid4 rule initial at37748736 37748736 :=
  (Continue.Padding.lift_segment fourth move37128923).append leg37748736

theorem thirtySeven : Segment grid4 rule initial at38797312 38797312 :=
  thirtySix.append leg38797312

theorem thirtyEight : Segment grid4 rule initial at39845888 39845888 :=
  thirtySeven.append leg39845888

theorem thirtyNine : Segment grid4 rule initial at40894464 40894464 :=
  thirtyEight.append leg40894464

theorem fifth : Segment grid4 rule initial at41499109 41499109 :=
  thirtyNine.append leg41499109

theorem fifth_hit : Hit rule 41499109 (-241,104) .west :=
  hit_of fifth rfl rfl

theorem replay : Segment grid5 rule initial at41943040 41943040 :=
  (Continue.Padding.lift_segment fifth move41499109).append leg41943040

theorem profile : Exact rule grid0 margins 41943040 := by
  have a : Exact rule grid0 west 34893276 :=
    first_profile.advance .west (first_hit.edge rfl) second.from_blank.2
  have b : Exact rule grid0 north 36100430 :=
    a.advance .north (second_hit.edge rfl) third.from_blank.2
  have c : Exact rule grid0 south 37128923 :=
    b.advance .south (third_hit.edge rfl) fourth.from_blank.2
  have d : Exact rule grid0 east 41499109 :=
    c.advance .east (fourth_hit.edge rfl) fifth.from_blank.2
  exact d.advance .west (fifth_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints, Fits rule grid0 (p t) t) :
    432978 ≤ cost (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints, Fits rule grid0 (allSides (r t)) t) :
    448400 ≤ cost (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht => profile.symmetric_minimum (endpoint ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 41943040) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow grid0 (margins t)) :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),aligned_grow _⟩

end AtlasFrontier.PilotForty
