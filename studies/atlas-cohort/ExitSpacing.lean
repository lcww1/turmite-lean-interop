import Mega24.LLRRRRLRRLRLRLRR

/-! A common starting proof for the frame-exit checkpoint experiment. -/
namespace AtlasFrontier.ExitSpacing
open TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Mega24.LLRRRRLRRLRLRLRR
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
set_option autoImplicit false

attribute [local irreducible] after23236170 at24477696

/-- Join only the original blocks before the test. Stop before either candidate
proves its first move. The expansion at 24,534,847 is still to be checked. -/
theorem opening : Segment grid5 (ant band) initial at24477696 24477696 := by
  have b0 := (block23248896.append block23265280).append (block23281664.append block23298048)
  have b1 := (block23314432.append block23330816).append (block23347200.append block23363584)
  have b2 := (block23379968.append block23396352).append (block23412736.append block23429120)
  have b3 := (block23445504.append block23461888).append (block23478272.append block23494656)
  have b4 := (block23511040.append block23527424).append (block23543808.append block23560192)
  have b5 := (block23576576.append block23592960).append (block23609344.append block23625728)
  have b6 := (block23642112.append block23658496).append (block23674880.append block23691264)
  have b7 := (block23707648.append block23724032).append (block23740416.append block23756800)
  have b8 := (block23773184.append block23789568).append (block23805952.append block23822336)
  have b9 := (block23838720.append block23855104).append (block23871488.append block23887872)
  have b10 := (block23904256.append block23920640).append (block23937024.append block23953408)
  have b11 := (block23969792.append block23986176).append (block24002560.append block24018944)
  have b12 := (block24035328.append block24051712).append (block24068096.append block24084480)
  have b13 := (block24100864.append block24117248).append (block24133632.append block24150016)
  have b14 := (block24166400.append block24182784).append (block24199168.append block24215552)
  have b15 := (block24231936.append block24248320).append (block24264704.append block24281088)
  have b16 := (block24297472.append block24313856).append (block24330240.append block24346624)
  have b17 := (block24363008.append block24379392).append (block24395776.append block24412160)
  have b18 := (block24428544.append block24444928).append (block24461312.append block24477696)
  have c0 := (Segment.append (Segment.append b0 b1) (Segment.append b2 b3))
  have c1 := (Segment.append (Segment.append b4 b5) (Segment.append b6 b7))
  have c2 := (Segment.append (Segment.append b8 b9) (Segment.append b10 b11))
  have c3 := (Segment.append (Segment.append b12 b13) (Segment.append b14 b15))
  have c4 := (Segment.append b16 (Segment.append b17 b18))
  exact (Segment.append (Segment.append lifted4 (Segment.append c0 c1)) (Segment.append c2 (Segment.append c3 c4)))

/-- Any proof of the candidate blocks in the smaller frame gives the same
first exit. It suffices to supply the moves up to the landing. -/
theorem first_exit (before : Segment grid5 (ant band) at24477696 at24534847 57151) :
    (∀ t, t < 24534847 → grid5.Inside (pos (ant band) blank t)) ∧
    pos (ant band) blank 24534847 = (168,99) ∧
    ¬ grid5.Inside (pos (ant band) blank 24534847) := by
  have prior : Segment grid5 (ant band) initial at24534847 24534847 := opening.append before
  refine ⟨prior.from_blank.2, ?_⟩
  unfold pos
  rw [prior.from_blank.1]
  decide +kernel

/-- The old encoding cannot simply be reused as the destination after this
eastward expansion. The tile keys change when a row gets wider. -/
theorem old_keys_rejected : pad5.check at24534847 at24534847 = false := by
  decide +kernel

/-- Tile (5, 1) moves from key 28 to key 29. Reading the old board with
the new width would incorrectly change the phase of a specific cell. -/
theorem rekey_witness :
    SparseReplay.read grid5 at24534847.board (-113,-153) = 0 ∧
    SparseReplay.read grid after24534847.board (-113,-153) = 0 ∧
    SparseReplay.read grid at24534847.board (-113,-153) = 1 := by
  decide +kernel

end AtlasFrontier.ExitSpacing
