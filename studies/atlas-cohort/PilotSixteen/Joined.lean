import PilotSixteen.West
import PilotSixteen.North
import PilotSixteen.Thirteen
import PilotSixteen.Fourteen
import PilotSixteen.Fifteen
import PilotSixteen.Sixteen

/-! Join the remaining stages and extract exact symmetric and
independent-margin requirements for every prefix. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotEight (Fits)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] walk

theorem thirteen : Segment grid6 rule initial at13631488 13631488 :=
  twelve.append leg13631488

theorem fourteen : Segment grid6 rule initial at14680064 14680064 :=
  thirteen.append leg14680064

theorem fifteen : Segment grid6 rule initial at15728640 15728640 :=
  fourteen.append leg15728640

theorem replay : Segment grid6 rule initial at16777216 16777216 :=
  fifteen.append leg16777216

/-- Reuse complete blocks and the first part of the next block to reach
the state from which the short guard starts. -/
theorem to_north : Segment grid6 rule fromFifteen at15565824 885760 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block14696448
    (Segment.append block14712832 block14729216)) (Segment.append block14745600 (Segment.append
    block14761984 block14778368))) (Segment.append (Segment.append block14794752 (Segment.append
    block14811136 block14827520)) (Segment.append (Segment.append block14843904 block14860288)
    (Segment.append block14876672 block14893056)))) (Segment.append (Segment.append
    (Segment.append block14909440 (Segment.append block14925824 block14942208)) (Segment.append
    (Segment.append block14958592 block14974976) (Segment.append block14991360 block15007744)))
    (Segment.append (Segment.append block15024128 (Segment.append block15040512 block15056896))
    (Segment.append (Segment.append block15073280 block15089664) (Segment.append block15106048
    block15122432))))) (Segment.append (Segment.append (Segment.append (Segment.append
    block15138816 (Segment.append block15155200 block15171584)) (Segment.append (Segment.append
    block15187968 block15204352) (Segment.append block15220736 block15237120))) (Segment.append
    (Segment.append block15253504 (Segment.append block15269888 block15286272)) (Segment.append
    (Segment.append block15302656 block15319040) (Segment.append block15335424 block15351808))))
    (Segment.append (Segment.append (Segment.append block15368192 (Segment.append block15384576
    block15400960)) (Segment.append (Segment.append block15417344 block15433728) (Segment.append
    block15450112 block15466496))) (Segment.append (Segment.append block15482880 (Segment.append
    block15499264 block15515648)) (Segment.append (Segment.append block15532032 block15548416)
    (Segment.append block15564800 part15565824))))))

theorem north : (∀ i, i < 15566608 → (pos rule blank i).2 < 160) ∧
    pos rule blank 15566608 = (-22,160) ∧ dir rule blank 15566608 = .north :=
  north_of (fourteen.append to_north)

theorem evidence : Evidence rule :=
  ⟨west5,north.1,north.2.1,whole_path replay.from_blank.1 tight (by unfold Contains; decide)⟩

theorem profile (n : Nat) (hn : n ≤ 16777216) (k : Nat) :
    Fits rule k n ↔ radius n ≤ k := by
  unfold radius
  by_cases h : n ≤ 12247105
  · rw [ite_eq_left h]
    by_cases old : n ≤ 8388608
    · exact PilotEight.profile n old k
    have r : PilotEight.radius n = 5 := by
      unfold PilotEight.radius
      repeat' first | omega | split
    rw [r]
    refine ⟨fun valid => ?_, fun ge => west5.earlier.weaken ge h⟩
    exact (PilotEight.profile 8388608 (by decide) k).mp
      (valid.weaken (Nat.le_refl _) (by omega))
  · rw [ite_eq_right h]
    have last : Fits rule 6 16777216 := replay.from_blank.2
    refine ⟨fun valid => ?_, fun ge => last.weaken ge hn⟩
    by_cases low : k ≤ 5
    · exact (h ((west5.horizon n).mp (valid.weaken low (Nat.le_refl _)))).elim
    · omega

end AtlasFrontier.PilotSixteen
