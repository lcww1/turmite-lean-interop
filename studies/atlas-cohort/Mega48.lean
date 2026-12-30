import Mega48.LLRRRRLRRLRLRLRR
import Mega48.Compact
import Mega40
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Four sharp frame horizons. Shifting the tile lattice saves a row
of tiles at this endpoint. Of the 180 origins for a minimum tiled frame,
exactly 12 place it entirely inside the replay frame. -/
namespace AtlasFrontier.Mega48
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega48.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 42387201) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 45744242) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 48122856) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 48223425) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n,
   Octa.horizon prior3 first_exit3.2.2 n⟩

abbrev finish := walk (ant band) blank 50331648

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (24,-34) ∧ finish.heading = .north := by
  rw [tight_endpoint]
  decide +kernel

/-- The support omits thirteen columns on the west, one on the east,
four rows on the south, and seven on the north. -/
theorem empty_margins :
    zeroStrip finish (-264) (-224) 13 448 ∧ zeroStrip finish 215 (-224) 1 448 ∧
    zeroStrip finish (-251) (-224) 466 4 ∧ zeroStrip finish (-251) 217 466 7 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-251,-75) = 1 ∧ finish.symbols (214,7) = 1 ∧
    finish.symbols (134,-220) = 2 ∧ finish.symbols (-9,216) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -251 ∧ 214 < f.west + f.width ∧
    f.south ≤ -220 ∧ 216 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-251,-75) (by rw [west]; decide)).1,
           (h (214,7) (by rw [east]; decide)).2.1,
           (h (134,-220) (by rw [south]; decide)).2.2.1,
           (h (-9,216) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-264,-224,480,448,4⟩ : Replay.Frame).Inside z at inside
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
    f.west ≤ -251 ∧ 214 < f.west + f.width ∧
    f.south ≤ -220 ∧ 216 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    466 ≤ f.width ∧ 437 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 480 ≤ f.width ∧ 448 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    2 ≤ p.left ∧ 1 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-232,-216,448,432,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ 480 ≤ p.target.width ∧ 464 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 232) % 16 = 0) (south : (f.south + 216) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -264 ∧ f.south = -232) := by
  have bounds := required_bounds eq
  change 480 ≤ f.width ∧ 464 ≤ f.height ∧ (f.width = 480 → f.height = 464 → _)
  omega

/-- Fifteen horizontal origins and twelve vertical origins work.
Only the current horizontal origin keeps the smaller frame inside the larger one. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 480) (hh : f.height = 448) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -265 ≤ f.west ∧ f.west ≤ -251 ∧ -231 ≤ f.south ∧ f.south ≤ -220) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -264 ∧ -231 ≤ f.south ∧ f.south ≤ -220) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-264,-232,480,464,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (0,0) = 9 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -251 ∧ 214 < f.west + f.width ∧
     f.south ≤ -220 ∧ 216 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-265) (-231) 15 12

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 180 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,480,448,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

def nested := placements (-264) (-231) 1 12

/-- All minimum tiled placements obtainable by taking a subrectangle of the
replay frame. Each permits a complete four-bit encoding. -/
theorem nested_origins :
    nested.Nodup ∧ nested.length = 12 ∧
    ∀ z : Cell, z ∈ nested ↔
      let f : Replay.Frame := ⟨z.1,z.2,480,448,4⟩
      Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  dsimp only
  rw [possible,nested,placements_mem]
  change _ ↔ Octa.Repack.contains ⟨-264,-232,480,464,4⟩ _ ∧ _
  simp only [Octa.Repack.contains]
  omega

def box : Replay.Frame := ⟨-251,-220,466,437,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      203642 ≤ f.width*f.height ∧
      (f.width*f.height = 203642 ↔
       f.west = -251 ∧ f.south = -220 ∧ f.width = 466 ∧ f.height = 437) := by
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 1059 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 4025 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 4937 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 5268 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 5742 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 5972 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 6078 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 6390 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 6642 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 6726 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 6861 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 6794 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 6659 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 6700 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 6753 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 6621 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 6500 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 6384 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 6318 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 6253 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 6019 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 5839 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 5719 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 5372 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 5052 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 4599 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 2888 := by decide +kernel
theorem strip27 : Repack.countRows tight reduced 432 16 = 470 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 154640 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0 (Repack.joinCount strip1 strip2))
    (Repack.joinCount (Repack.joinCount strip3 strip4) (Repack.joinCount strip5 strip6)))
    (Repack.joinCount (Repack.joinCount strip7 (Repack.joinCount strip8 strip9))
    (Repack.joinCount (Repack.joinCount strip10 strip11) (Repack.joinCount strip12 strip13))))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip14 (Repack.joinCount strip15 strip16))
    (Repack.joinCount (Repack.joinCount strip17 strip18) (Repack.joinCount strip19 strip20)))
    (Repack.joinCount (Repack.joinCount strip21 (Repack.joinCount strip22 strip23))
    (Repack.joinCount (Repack.joinCount strip24 strip25) (Repack.joinCount strip26 strip27)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 154640 ∧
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
  (MovingReplay.run grid (ant band) 11 at50323456).get (by decide +kernel)

/-- The final short interval can be certified without a later checkpoint. -/
theorem last : Segment grid (ant band) at50323456 middle 11 :=
  MovingReplay.certify (by decide +kernel)

/-- Cutting the already checked full interval recovers the same checkpoint. -/
theorem both :
    Segment grid (ant band) at50323456 middle 11 ∧
    Segment grid (ant band) middle at50324480 1013 :=
  (ReplayCut.cut part50324480 (by decide) (by decide : 11 ≤ 1024)).2

/-- The independently checked complete and subdivided intervals meet at the
same full trie. The eleven-move boundary is internal to the frame. -/
theorem rejoin :
    MovingReplay.check grid (ant band) middle 1013 at50324480 = true ∧
    MovingReplay.check grid (ant band) middle 1012 at50324480 = false ∧
    middle.cell = (42,-187) ∧ middle.heading = .east := by decide +kernel

theorem piece : Segment grid (ant band) at50315264 middle 8203 :=
  Segment.append ((Segment.append (Segment.append (Segment.append part50316288 part50317312) (Segment.append
    part50318336 part50319360)) (Segment.append (Segment.append part50320384 part50321408)
    (Segment.append part50322432 part50323456))))
    both.1

theorem from_blank : Segment grid (ant band) initial middle 50323467 := by
  have lastFrame : Segment grid (ant band) after48223425 at50315264 2091839 :=
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append
    (Segment.append (Segment.append block48234496 block48250880) (Segment.append block48267264
    block48283648)) (Segment.append (Segment.append block48300032 block48316416) (Segment.append
    block48332800 block48349184))) (Segment.append (Segment.append (Segment.append block48365568
    block48381952) (Segment.append block48398336 block48414720)) (Segment.append (Segment.append
    block48431104 block48447488) (Segment.append block48463872 block48480256)))) (Segment.append
    (Segment.append (Segment.append (Segment.append block48496640 block48513024) (Segment.append
    block48529408 block48545792)) (Segment.append (Segment.append block48562176 block48578560)
    (Segment.append block48594944 block48611328))) (Segment.append (Segment.append (Segment.append
    block48627712 block48644096) (Segment.append block48660480 block48676864)) (Segment.append
    (Segment.append block48693248 block48709632) (Segment.append block48726016 block48742400)))))
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block48758784
    block48775168) (Segment.append block48791552 block48807936)) (Segment.append (Segment.append
    block48824320 block48840704) (Segment.append block48857088 block48873472))) (Segment.append
    (Segment.append (Segment.append block48889856 block48906240) (Segment.append block48922624
    block48939008)) (Segment.append (Segment.append block48955392 block48971776) (Segment.append
    block48988160 block49004544)))) (Segment.append (Segment.append (Segment.append
    (Segment.append block49020928 block49037312) (Segment.append block49053696 block49070080))
    (Segment.append (Segment.append block49086464 block49102848) (Segment.append block49119232
    block49135616))) (Segment.append (Segment.append (Segment.append block49152000 block49168384)
    (Segment.append block49184768 block49201152)) (Segment.append (Segment.append block49217536
    block49233920) (Segment.append block49250304 block49266688)))))) (Segment.append
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block49283072
    block49299456) (Segment.append block49315840 block49332224)) (Segment.append (Segment.append
    block49348608 block49364992) (Segment.append block49381376 block49397760))) (Segment.append
    (Segment.append (Segment.append block49414144 block49430528) (Segment.append block49446912
    block49463296)) (Segment.append (Segment.append block49479680 block49496064) (Segment.append
    block49512448 block49528832)))) (Segment.append (Segment.append (Segment.append
    (Segment.append block49545216 block49561600) (Segment.append block49577984 block49594368))
    (Segment.append (Segment.append block49610752 block49627136) (Segment.append block49643520
    block49659904))) (Segment.append (Segment.append (Segment.append block49676288 block49692672)
    (Segment.append block49709056 block49725440)) (Segment.append (Segment.append block49741824
    block49758208) (Segment.append block49774592 block49790976))))) (Segment.append
    (Segment.append (Segment.append (Segment.append (Segment.append block49807360 block49823744)
    (Segment.append block49840128 block49856512)) (Segment.append (Segment.append block49872896
    block49889280) (Segment.append block49905664 block49922048))) (Segment.append (Segment.append
    (Segment.append block49938432 block49954816) (Segment.append block49971200 block49987584))
    (Segment.append (Segment.append block50003968 block50020352) (Segment.append block50036736
    block50053120)))) (Segment.append (Segment.append (Segment.append (Segment.append
    block50069504 block50085888) (Segment.append block50102272 block50118656)) (Segment.append
    (Segment.append block50135040 block50151424) (Segment.append block50167808 block50184192)))
    (Segment.append (Segment.append (Segment.append block50200576 block50216960) (Segment.append
    block50233344 block50249728)) (Segment.append (Segment.append block50266112 block50282496)
    (Segment.append block50298880 block50315264)))))))
  exact (lifted3.append lastFrame).append piece

theorem pose : pos (ant band) blank 50323467 = (42,-187) ∧
    dir (ant band) blank 50323467 = .east := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i ≤ 50323467 → grid.Inside (pos (ant band) blank i) := by
  intro i hi
  exact replay.from_blank.2 _ (by omega)

end Partial

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -252} a) ∧
    (¬ ∃ a, finish = decode {box with south := -219} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at42387201 = none ∧
    MovingReplay.run grid1 (ant band) 1 after42387201 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at45744242 = none ∧
    MovingReplay.run grid2 (ant band) 1 after45744242 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at48122856 = none ∧
    MovingReplay.run grid3 (ant band) 1 after48122856 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at48223425 = none ∧
    MovingReplay.run grid (ant band) 1 after48223425 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at42387201 at42387201 = false ∧
    pad1.check at45744242 at45744242 = false ∧
    pad2.check at48122856 at48122856 = true ∧
    pad3.check at48223425 at48223425 = false ∧
    pad3.check at48223425 {after48223425 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid3 (ant band) at48223232 192 at48223425 = false ∧
    MovingReplay.check grid3 (ant band) at48223425 831 at48224256 = false ∧
    MovingReplay.check grid (ant band) after48223425 830 at48224256 = false := by decide +kernel

theorem reject_final :
    let stale := {at50331648 with board := at50331648.board.write 346 (at50330624.board.lookup 346)}
    let missing := {at50331648 with board := at50331648.board.write 436 0}
    MovingReplay.check grid (ant band) at50330624 1024 stale = false ∧
    MovingReplay.check grid (ant band) at50330624 1024 missing = false ∧
    MovingReplay.check grid (ant band) at50330624 1024 {at50331648 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at50330624 1024 {at50331648 with cell := (24,-33)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at50331648 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at50331648 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at50331648 {tight with west := -265} reduced = false ∧
    Octa.Repack.check grid at50331648 {tight with south := -233} reduced = false :=
  by decide +kernel

theorem final_pose : at50331648.cell = (24,-34) ∧ at50331648.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega48
