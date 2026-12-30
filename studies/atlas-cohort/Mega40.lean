import Mega40.LLRRRRLRRLRLRLRR
import Mega40.Compact
import Mega32
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Four sharp frame horizons. The replay frame is already minimal in whole
tiles. Exactly 182 origins work if the tile lattice can shift, but only one
keeps the minimum frame inside the replay frame. -/
namespace AtlasFrontier.Mega40
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega40.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 36090073) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 36399520) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 37139350) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 40358043) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n,
   Octa.horizon prior3 first_exit3.2.2 n⟩

/-- With the current lattice a repack is the identity. -/
theorem LLRRRRLRRLRLRLRR.repacked :
    Octa.Repack.check grid at41943040 tight reduced = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro j _
  apply List.all_eq_true.mpr
  intro i _
  exact decide_eq_true rfl

abbrev finish := walk (ant band) blank 41943040

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (-126,-100) ∧ finish.heading = .south := by
  rw [tight_endpoint]
  decide +kernel

/-- The support omits three columns on the west, nine on the east,
five rows on the south, and eight on the north. -/
theorem empty_margins :
    zeroStrip finish (-232) (-216) 3 432 ∧ zeroStrip finish 207 (-216) 9 432 ∧
    zeroStrip finish (-229) (-216) 436 5 ∧ zeroStrip finish (-229) 208 436 8 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-229,-75) = 2 ∧ finish.symbols (206,5) = 1 ∧
    finish.symbols (-69,-211) = 1 ∧ finish.symbols (-26,207) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -229 ∧ 206 < f.west + f.width ∧
    f.south ≤ -211 ∧ 207 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-229,-75) (by rw [west]; decide)).1,
           (h (206,5) (by rw [east]; decide)).2.1,
           (h (-69,-211) (by rw [south]; decide)).2.2.1,
           (h (-26,207) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-232,-216,448,432,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    obtain ⟨left,right,below,above⟩ := empty_margins
    have west := mt (zeroStrip_sound left z) nz
    have south := mt (zeroStrip_sound below z) nz
    have east := mt (zeroStrip_sound right z) nz
    have north := mt (zeroStrip_sound above z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -229 ∧ 206 < f.west + f.width ∧
    f.south ≤ -211 ∧ 207 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    436 ≤ f.width ∧ 419 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 448 ≤ f.width ∧ 432 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 1 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-216,-200,416,400,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 448 ≤ p.target.width ∧ 432 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 216) % 16 = 0) (south : (f.south + 200) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -232 ∧ f.south = -216) := by
  have bounds := required_bounds eq
  change 448 ≤ f.width ∧ 432 ≤ f.height ∧ (f.width = 448 → f.height = 432 → _)
  omega

/-- Thirteen possible horizontal origins and fourteen vertical origins.
Only the current frame also lies inside the replay frame. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 448) (hh : f.height = 432) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -241 ≤ f.west ∧ f.west ≤ -229 ∧ -224 ≤ f.south ∧ f.south ≤ -211) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -232 ∧ f.south = -216) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-232,-216,448,432,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (0,1) = 15 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -229 ∧ 206 < f.west + f.width ∧
     f.south ≤ -211 ∧ 207 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,1) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-241) (-224) 13 14

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 182 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,448,432,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

def box : Replay.Frame := ⟨-229,-211,436,419,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      182684 ≤ f.width*f.height ∧
      (f.width*f.height = 182684 ↔
       f.west = -229 ∧ f.south = -211 ∧ f.width = 436 ∧ f.height = 419) := by
  refine ⟨(possible box).mpr (by decide),?_⟩
  intro f a h
  obtain ⟨w,y⟩ := minimum_size h
  refine ⟨Nat.mul_le_mul w y,?_,?_⟩
  · have b := required_bounds h
    have := Nat.mul_le_mul_left f.width y
    have := Nat.mul_le_mul_right f.height w
    omega
  · rintro ⟨_,_,x,z⟩
    rw [x,z]

/-- A concrete four-bit encoding of the unique smallest logical rectangle.
Only part of the last column and row of tiles belongs to this frame. -/
def minimalSnapshot := Balance.encode box (decode tight reduced)

section
attribute [local irreducible] Board.Pruned Balance.encode
theorem minimal_endpoint :
    finish = decode box minimalSnapshot ∧ minimalSnapshot.board.Pruned := by
  unfold minimalSnapshot
  have fit := (Balance.encodable_iff box finish).mp minimum.1
  rw [tight_endpoint] at fit ⊢
  exact ⟨(Balance.decode_encode box (decode tight reduced) fit).symm,
    Balance.pruned box (decode tight reduced)⟩

end

/- Separate kernel checks for disjoint strips. The balanced join uses the
indices in the theorem statements without unfolding the cell counts. -/
theorem strip0 : Repack.countRows tight reduced 0 16 = 403 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 3110 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 4521 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 4862 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 5015 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 5366 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 5455 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 5923 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 6206 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 6288 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 6361 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 6206 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 6232 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 6225 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 6157 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 6117 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 6057 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 5771 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 5764 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 5611 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 5516 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 5428 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 5099 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 4834 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 4314 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 2515 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 233 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 135589 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0 (Repack.joinCount strip1 strip2))
    (Repack.joinCount strip3 (Repack.joinCount strip4 strip5)))
    (Repack.joinCount (Repack.joinCount strip6 (Repack.joinCount strip7 strip8))
    (Repack.joinCount (Repack.joinCount strip9 strip10) (Repack.joinCount strip11 strip12))))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip13 (Repack.joinCount strip14 strip15))
    (Repack.joinCount (Repack.joinCount strip16 strip17) (Repack.joinCount strip18 strip19)))
    (Repack.joinCount (Repack.joinCount strip20 (Repack.joinCount strip21 strip22))
    (Repack.joinCount (Repack.joinCount strip23 strip24) (Repack.joinCount strip25 strip26)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 135589 ∧
      ∀ z, z ∈ cells ↔ finish.symbols z ≠ 0 := by
  rw [tight_endpoint]
  refine ⟨SnapshotCells.enumerate tight reduced,SnapshotCells.distinct _ _,?_,
    SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length]
  have h := strips
  unfold Repack.countRows at h
  rw [← List.range_eq_range'] at h
  exact h

namespace Partial

/-- The proposed entrance falls 8,203 moves into its last 16,384-move block.
Test that same offset within the last block verified here. -/
def middle : Snapshot :=
  (MovingReplay.run grid (ant band) 11 at41934848).get (by decide +kernel)

/-- The final short interval can be certified without a later checkpoint. -/
theorem last : Segment grid (ant band) at41934848 middle 11 :=
  MovingReplay.certify (by decide +kernel)

/-- Cutting the already checked full interval recovers the same checkpoint. -/
theorem both :
    Segment grid (ant band) at41934848 middle 11 ∧
    Segment grid (ant band) middle at41935872 1013 :=
  (ReplayCut.cut part41935872 (by decide) (by decide : 11 ≤ 1024)).2

/-- The independently checked complete and subdivided intervals meet at the
same full trie. The eleven-move boundary is internal to the frame. -/
theorem rejoin :
    MovingReplay.check grid (ant band) middle 1013 at41935872 = true ∧
    MovingReplay.check grid (ant band) middle 1012 at41935872 = false ∧
    middle.cell = (-198,-17) ∧ middle.heading = .west := by decide +kernel

theorem piece : Segment grid (ant band) at41926656 middle 8203 :=
  Segment.append (Segment.append (Segment.append (Segment.append part41927680 part41928704) (Segment.append
    part41929728 part41930752)) (Segment.append (Segment.append part41931776 part41932800)
    (Segment.append part41933824 part41934848)))
    last

theorem from_blank : Segment grid (ant band) initial middle 41934859 := by
  have lastFrame : Segment grid (ant band) after40358043 at41926656 1568613 :=
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append
    (Segment.append block40370176 (Segment.append block40386560 block40402944)) (Segment.append
    block40419328 (Segment.append block40435712 block40452096))) (Segment.append (Segment.append
    block40468480 (Segment.append block40484864 block40501248)) (Segment.append block40517632
    (Segment.append block40534016 block40550400)))) (Segment.append (Segment.append
    (Segment.append block40566784 (Segment.append block40583168 block40599552)) (Segment.append
    block40615936 (Segment.append block40632320 block40648704))) (Segment.append (Segment.append
    block40665088 (Segment.append block40681472 block40697856)) (Segment.append block40714240
    (Segment.append block40730624 block40747008))))) (Segment.append (Segment.append
    (Segment.append (Segment.append block40763392 (Segment.append block40779776 block40796160))
    (Segment.append block40812544 (Segment.append block40828928 block40845312))) (Segment.append
    (Segment.append block40861696 (Segment.append block40878080 block40894464)) (Segment.append
    block40910848 (Segment.append block40927232 block40943616)))) (Segment.append (Segment.append
    (Segment.append block40960000 (Segment.append block40976384 block40992768)) (Segment.append
    block41009152 (Segment.append block41025536 block41041920))) (Segment.append (Segment.append
    block41058304 (Segment.append block41074688 block41091072)) (Segment.append block41107456
    (Segment.append block41123840 block41140224)))))) (Segment.append (Segment.append
    (Segment.append (Segment.append (Segment.append block41156608 (Segment.append block41172992
    block41189376)) (Segment.append block41205760 (Segment.append block41222144 block41238528)))
    (Segment.append (Segment.append block41254912 (Segment.append block41271296 block41287680))
    (Segment.append block41304064 (Segment.append block41320448 block41336832)))) (Segment.append
    (Segment.append (Segment.append block41353216 (Segment.append block41369600 block41385984))
    (Segment.append block41402368 (Segment.append block41418752 block41435136))) (Segment.append
    (Segment.append block41451520 (Segment.append block41467904 block41484288)) (Segment.append
    block41500672 (Segment.append block41517056 block41533440))))) (Segment.append (Segment.append
    (Segment.append (Segment.append block41549824 (Segment.append block41566208 block41582592))
    (Segment.append block41598976 (Segment.append block41615360 block41631744))) (Segment.append
    (Segment.append block41648128 (Segment.append block41664512 block41680896)) (Segment.append
    block41697280 (Segment.append block41713664 block41730048)))) (Segment.append (Segment.append
    (Segment.append block41746432 (Segment.append block41762816 block41779200)) (Segment.append
    block41795584 (Segment.append block41811968 block41828352))) (Segment.append (Segment.append
    block41844736 (Segment.append block41861120 block41877504)) (Segment.append block41893888
    (Segment.append block41910272 block41926656)))))))
  exact (lifted3.append lastFrame).append piece

theorem pose : pos (ant band) blank 41934859 = (-198,-17) ∧
    dir (ant band) blank 41934859 = .west := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i ≤ 41934859 → grid.Inside (pos (ant band) blank i) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact from_blank.from_blank.2 i h
  · rw [pose.1]
    decide

end Partial

namespace Fallback

/- Recheck all four production frame changes with a 512-move clock.
Only the longer side of each split needs a new checkpoint. -/
def at36090368 : Snapshot :=
  (MovingReplay.run grid1 (ant band) 295 after36090073).get (by decide +kernel)

theorem west :
    Segment grid0 (ant band) at36089856 at36090073 217 ∧
    pad0.check at36090073 after36090073 = true ∧
    Segment grid1 (ant band) after36090073 at36090880 807 := by
  have a : Segment grid1 (ant band) after36090073 at36090368 295 :=
    MovingReplay.certify (by decide +kernel)
  have b : Segment grid1 (ant band) at36090368 at36090880 512 :=
    MovingReplay.certify (by decide +kernel)
  exact ⟨part36090073, transported0, a.append b⟩

def at36399616 : Snapshot :=
  (MovingReplay.run grid2 (ant band) 96 after36399520).get (by decide +kernel)

theorem north :
    Segment grid1 (ant band) at36399104 at36399520 416 ∧
    pad1.check at36399520 after36399520 = true ∧
    Segment grid2 (ant band) after36399520 at36400128 608 := by
  have a : Segment grid2 (ant band) after36399520 at36399616 96 :=
    MovingReplay.certify (by decide +kernel)
  have b : Segment grid2 (ant band) at36399616 at36400128 512 :=
    MovingReplay.certify (by decide +kernel)
  exact ⟨part36399520, transported1, a.append b⟩

def at37138944 : Snapshot :=
  (MovingReplay.run grid2 (ant band) 512 at37138432).get (by decide +kernel)

theorem south :
    Segment grid2 (ant band) at37138432 at37139350 918 ∧
    pad2.check at37139350 after37139350 = true ∧
    Segment grid3 (ant band) after37139350 at37139456 106 := by
  have a : Segment grid2 (ant band) at37138432 at37138944 512 :=
    MovingReplay.certify (by decide +kernel)
  have b : Segment grid2 (ant band) at37138944 at37139350 406 :=
    MovingReplay.certify (by decide +kernel)
  exact ⟨a.append b, transported2, part37139456⟩

def at40358400 : Snapshot :=
  (MovingReplay.run grid (ant band) 357 after40358043).get (by decide +kernel)

theorem east :
    Segment grid3 (ant band) at40357888 at40358043 155 ∧
    pad3.check at40358043 after40358043 = true ∧
    Segment grid (ant band) after40358043 at40358912 869 := by
  have a : Segment grid (ant band) after40358043 at40358400 357 :=
    MovingReplay.certify (by decide +kernel)
  have b : Segment grid (ant band) at40358400 at40358912 512 :=
    MovingReplay.certify (by decide +kernel)
  exact ⟨part40358043, transported3, a.append b⟩

end Fallback

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -230} a) ∧
    (¬ ∃ a, finish = decode {box with south := -210} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at36090073 = none ∧
    MovingReplay.run grid1 (ant band) 1 after36090073 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at36399520 = none ∧
    MovingReplay.run grid2 (ant band) 1 after36399520 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at37139350 = none ∧
    MovingReplay.run grid3 (ant band) 1 after37139350 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at40358043 = none ∧
    MovingReplay.run grid (ant band) 1 after40358043 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at36090073 at36090073 = false ∧
    pad1.check at36399520 at36399520 = true ∧
    pad2.check at37139350 at37139350 = false ∧
    pad3.check at40358043 at40358043 = false ∧
    pad3.check at40358043 {after40358043 with heading := .west} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid3 (ant band) at40357888 154 at40358043 = false ∧
    MovingReplay.check grid3 (ant band) at40358043 869 at40358912 = false ∧
    MovingReplay.check grid (ant band) after40358043 868 at40358912 = false := by decide +kernel

theorem reject_final :
    let stale := {at41943040 with board := at41943040.board.write 201 (at41942016.board.lookup 201)}
    let missing := {at41943040 with board := at41943040.board.write 377 0}
    MovingReplay.check grid (ant band) at41942016 1024 stale = false ∧
    MovingReplay.check grid (ant band) at41942016 1024 missing = false ∧
    MovingReplay.check grid (ant band) at41942016 1024 {at41943040 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at41942016 1024 {at41943040 with cell := (-126,-99)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at41943040 tight {reduced with heading := .north} = false ∧
    Octa.Repack.check grid at41943040 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at41943040 {tight with west := -233} reduced = false ∧
    Octa.Repack.check grid at41943040 {tight with south := -217} reduced = false :=
  by decide +kernel

theorem final_pose : at41943040.cell = (-126,-100) ∧ at41943040.heading = .south :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega40
