import PilotTwentyFour.West
import PilotTwentyFour.Hidden
import PilotTwentyFour.Aligned
import PilotTwentyFour.Eighteen
import PilotTwentyFour.Nineteen
import PilotTwentyFour.Twenty
import PilotTwentyFour.TwentyOne
import PilotTwentyFour.TwentyTwo
import PilotTwentyFour.TwentyThree
import PilotTwentyFour.TwentyFour

/-! The full replay, the five changes of representation, and two
additional margins recoverable from internal checkpoints. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotSixteen (Margins)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem eighteen : Segment grid1 rule initial at18874368 18874368 :=
  seventeen.append leg18874368

theorem nineteen : Segment grid1 rule initial at19922944 19922944 :=
  eighteen.append leg19922944

theorem second : Segment grid1 rule initial at20437979 20437979 :=
  nineteen.append leg20437979

theorem second_hit : Hit rule 20437979 (176,-85) .east :=
  hit_of second rfl rfl

theorem twenty : Segment grid2 rule initial at20971520 20971520 :=
  (Continue.Padding.lift_segment second move20437979).append leg20971520

theorem twentyOne : Segment grid2 rule initial at22020096 22020096 :=
  twenty.append leg22020096

theorem third : Segment grid2 rule initial at22982141 22982141 :=
  twentyOne.append leg22982141

theorem third_hit : Hit rule 22982141 (-193,80) .west :=
  hit_of third rfl rfl

theorem fourth : Segment grid3 rule initial at23052416 23052416 :=
  (Continue.Padding.lift_segment third move22982141).append leg23052416

theorem fourth_hit : Hit rule 23052416 (8,176) .north :=
  hit_of fourth rfl rfl

theorem twentyTwo : Segment grid4 rule initial at23068672 23068672 :=
  (Continue.Padding.lift_segment fourth move23052416).append leg23068672

theorem fifth : Segment grid4 rule initial at23622218 23622218 :=
  twentyTwo.append leg23622218

theorem fifth_hit : Hit rule 23622218 (41,-193) .south :=
  hit_of fifth rfl rfl

theorem twentyThree : Segment grid5 rule initial at24117248 24117248 :=
  (Continue.Padding.lift_segment fifth move23622218).append leg24117248

theorem replay : Segment grid5 rule initial at25165824 25165824 :=
  twentyThree.append leg25165824

theorem profile : Exact rule grid0 margins 25165824 := by
  have a : Exact rule grid0 west 20437979 :=
    first_profile.advance .west (first_hit.edge rfl) second.from_blank.2
  have b : Exact rule grid0 east 22982141 :=
    a.advance .east (second_hit.edge rfl) third.from_blank.2
  have c : Exact rule grid0 twice 23052416 :=
    b.advance .west (third_hit.edge rfl) fourth.from_blank.2
  have d : Exact rule grid0 top 23622218 :=
    c.advance .north (fourth_hit.edge rfl) fifth.from_blank.2
  exact d.advance .south (fifth_hit.edge rfl) replay.from_blank.2

/- Reuse whole blocks and the first few parts of each guard's block. -/
theorem to_east : Segment grid1 rule initial at17370112 17370112 :=
  (Segment.append (Segment.append (Segment.append widened block17268736) (Segment.append
    block17285120 (Segment.append block17301504 block17317888))) (Segment.append (Segment.append
    block17334272 (Segment.append block17350656 block17367040)) (Segment.append part17368064
    (Segment.append part17369088 part17370112))))

theorem to_south : Segment grid1 rule initial at18503680 18503680 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append seventeen
    (Segment.append block17842176 block17858560)) (Segment.append block17874944 (Segment.append
    block17891328 block17907712))) (Segment.append (Segment.append block17924096 (Segment.append
    block17940480 block17956864)) (Segment.append block17973248 (Segment.append block17989632
    block18006016)))) (Segment.append (Segment.append (Segment.append block18022400
    (Segment.append block18038784 block18055168)) (Segment.append block18071552 (Segment.append
    block18087936 block18104320))) (Segment.append (Segment.append block18120704 (Segment.append
    block18137088 block18153472)) (Segment.append block18169856 (Segment.append block18186240
    block18202624))))) (Segment.append (Segment.append (Segment.append (Segment.append
    block18219008 (Segment.append block18235392 block18251776)) (Segment.append block18268160
    (Segment.append block18284544 block18300928))) (Segment.append (Segment.append block18317312
    (Segment.append block18333696 block18350080)) (Segment.append block18366464 (Segment.append
    block18382848 block18399232)))) (Segment.append (Segment.append (Segment.append
    block18415616 (Segment.append block18432000 block18448384)) (Segment.append block18464768
    (Segment.append block18481152 block18497536))) (Segment.append (Segment.append part18498560
    (Segment.append part18499584 part18500608)) (Segment.append part18501632 (Segment.append
    part18502656 part18503680))))))

theorem hidden_east : (∀ i, i < 17371007 → (pos rule blank i).1 < 160) ∧
    Hit rule 17371007 (160,-13) .east := by
  obtain ⟨early,hit⟩ := guard_sound to_east (east_earlier to_east) east_guard
  exact ⟨fun i h => of_decide_eq_true (early i h),hit⟩

theorem hidden_south : (∀ i, i < 18503910 → -176 ≤ (pos rule blank i).2) ∧
    Hit rule 18503910 (51,-177) .south := by
  obtain ⟨early,hit⟩ := guard_sound to_south (south_earlier to_south) south_guard
  exact ⟨fun i h => of_decide_eq_true (early i h),hit⟩

theorem compact : Exact rule small least 25165824 := by
  have a : Exact rule small noneYet 17252713 := by
    apply base_exact
    intro i hi
    have box := first.from_blank.2 i hi
    exact ⟨box.1,hidden_east.1 i (by omega),hidden_south.1 i (by omega),box.2.2.2⟩
  have b : Exact rule small west 17371007 := by
    apply a.advance .west (first_hit.edge rfl)
    intro i hi
    have box := second.from_blank.2 i (by omega)
    exact ⟨box.1,hidden_east.1 i hi,hidden_south.1 i (by omega),box.2.2.2⟩
  have c : Exact rule small extraEast 18503910 := by
    apply b.advance .east (hidden_east.2.edge rfl)
    intro i hi
    have box := second.from_blank.2 i (by omega)
    exact ⟨box.1,box.2.1,hidden_south.1 i hi,box.2.2.2⟩
  have d : Exact rule small extraSouth 20437979 :=
    c.advance .south (hidden_south.2.edge rfl) second.from_blank.2
  have e : Exact rule small eastAgain 22982141 :=
    d.advance .east (second_hit.edge rfl) third.from_blank.2
  have g : Exact rule small twiceSmall 23052416 :=
    e.advance .west (third_hit.edge rfl) fourth.from_blank.2
  have h : Exact rule small topSmall 23622218 :=
    g.advance .north (fourth_hit.edge rfl) fifth.from_blank.2
  exact h.advance .south (fifth_hit.edge rfl) replay.from_blank.2

theorem optimal (p : Nat → Margins) (h : ∀ t ∈ endpoints, Fits rule grid0 (p t) t) :
    285510 ≤ cost (fun n => slots grid0 (p n)) := by
  rw [← totals.2.1]
  exact cost_mono fun _ ht => profile.minimum (endpoint ht).2 (h _ ht)

theorem symmetric_optimal (r : Nat → Nat)
    (h : ∀ t ∈ endpoints, Fits rule grid0 (allSides (r t)) t) :
    318142 ≤ cost (fun n => slots grid0 (allSides (r n))) := by
  rw [← totals.1]
  exact cost_mono fun _ ht => profile.symmetric_minimum (endpoint ht).2 (h _ ht)

theorem attained (t : Nat) (h : t ≤ 25165824) :
    Fits rule grid0 (margins t) t ∧ Fits rule grid0 (symmetric t) t ∧
    Aligned (grow small (least t)) ∧ Fits rule small (least t) t :=
  ⟨profile.attain h,(profile.symmetric h _).mpr (Nat.le_refl _),
   aligned_grow _,compact.attain h⟩

end AtlasFrontier.PilotTwentyFour
