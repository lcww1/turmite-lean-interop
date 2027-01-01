import PilotFiftySix.North
import PilotFiftySix.Footprints
import PilotFiftySix.Fifty
import PilotFiftySix.FiftyOne
import PilotFiftySix.FiftyTwo
import PilotFiftySix.FiftyThree
import PilotFiftySix.FiftyFour
import PilotFiftySix.FiftyFive
import PilotFiftySix.FiftySix

/-! The eight stages share full snapshots. Each enlargement follows
a proved first exit and preserves the entire state. -/
namespace AtlasFrontier.PilotFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned Hit hit_of Exact Fits slots grow allSides)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem fifty : Segment grid1 rule initial at52428800 52428800 :=
  fortyNine.append leg52428800

theorem fiftyOne : Segment grid1 rule initial at53477376 53477376 :=
  fifty.append leg53477376

theorem fiftyTwo : Segment grid1 rule initial at54525952 54525952 :=
  fiftyOne.append leg54525952

theorem fiftyThree : Segment grid1 rule initial at55574528 55574528 :=
  fiftyTwo.append leg55574528

theorem fiftyFour : Segment grid1 rule initial at56623104 56623104 :=
  fiftyThree.append leg56623104

theorem second : Segment grid1 rule initial at56975451 56975451 :=
  fiftyFour.append leg56975451

theorem second_hit : Hit rule 56975451 (256,-45) .east :=
  hit_of second rfl rfl

theorem fiftyFive : Segment grid2 rule initial at57671680 57671680 :=
  (Continue.Padding.lift_segment second move56975451).append leg57671680

theorem replay : Segment grid2 rule initial at58720256 58720256 :=
  fiftyFive.append leg58720256

theorem second_profile : Exact rule grid0 north 56975451 :=
  first_profile.advance .north (first_hit.edge rfl) second.from_blank.2

theorem profile : Exact rule grid0 margins 58720256 :=
  second_profile.advance .east (second_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (p t) t) :
    559251 ≤ cost 16384 (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints 16384, Fits rule grid0 (allSides (r t)) t) :
    601776 ≤ cost 16384 (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht =>
    profile.symmetric_minimum (endpoint (d := 16384) (by unfold Offset; decide) ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 58720256) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow grid0 (margins t)) :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),aligned_grow _⟩

end AtlasFrontier.PilotFiftySix
