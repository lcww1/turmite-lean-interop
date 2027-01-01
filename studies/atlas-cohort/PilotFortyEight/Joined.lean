import PilotFortyEight.North
import PilotFortyEight.Footprints
import PilotFortyEight.FortyTwo
import PilotFortyEight.FortyThree
import PilotFortyEight.FortyFour
import PilotFortyEight.FortyFive
import PilotFortyEight.FortySix
import PilotFortyEight.FortySeven
import PilotFortyEight.FortyEight

/-! The eight stages share full snapshots. Each enlargement follows
a proved first exit and preserves the entire state. -/
namespace AtlasFrontier.PilotFortyEight
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned Hit hit_of Exact Fits slots grow allSides)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem fortyTwo : Segment grid2 rule initial at44040192 44040192 :=
  fortyOne.append leg44040192

theorem fortyThree : Segment grid2 rule initial at45088768 45088768 :=
  fortyTwo.append leg45088768

theorem third : Segment grid2 rule initial at45173967 45173967 :=
  fortyThree.append leg45173967

theorem third_hit : Hit rule 45173967 (240,-97) .east :=
  hit_of third rfl rfl

theorem fortyFour : Segment grid3 rule initial at46137344 46137344 :=
  (Continue.Padding.lift_segment third move45173967).append leg46137344

theorem fourth : Segment grid3 rule initial at46178434 46178434 :=
  fortyFour.append leg46178434

theorem fourth_hit : Hit rule 46178434 (55,-257) .south :=
  hit_of fourth rfl rfl

theorem fortyFive : Segment grid4 rule initial at47185920 47185920 :=
  (Continue.Padding.lift_segment fourth move46178434).append leg47185920

theorem fortySix : Segment grid4 rule initial at48234496 48234496 :=
  fortyFive.append leg48234496

theorem fortySeven : Segment grid4 rule initial at49283072 49283072 :=
  fortySix.append leg49283072

theorem fifth : Segment grid4 rule initial at49911361 49911361 :=
  fortySeven.append leg49911361

theorem fifth_hit : Hit rule 49911361 (-257,34) .west :=
  hit_of fifth rfl rfl

theorem replay : Segment grid5 rule initial at50331648 50331648 :=
  (Continue.Padding.lift_segment fifth move49911361).append leg50331648

theorem profile : Exact rule grid0 margins 50331648 := by
  have a : Exact rule grid0 south 45173967 :=
    second_profile.advance .south (second_hit.edge rfl) third.from_blank.2
  have b : Exact rule grid0 east 46178434 :=
    a.advance .east (third_hit.edge rfl) fourth.from_blank.2
  have c : Exact rule grid0 twice 49911361 :=
    b.advance .south (fourth_hit.edge rfl) fifth.from_blank.2
  exact c.advance .west (fifth_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (p t) t) :
    507936 ≤ cost 16384 (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (allSides (r t)) t) :
    551724 ≤ cost 16384 (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht =>
    profile.symmetric_minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 50331648) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow grid0 (margins t)) :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),aligned_grow _⟩

end AtlasFrontier.PilotFortyEight
