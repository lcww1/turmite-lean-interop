import Mega56.LLRRRRLRRLRLRLRR
import Mega56.Compact
import Mega48
import Mega56Handoff
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Four sharp frame horizons, a compact endpoint and a conditional path
to the entrance test. All 48 minimum tiled placements lie inside the replay frame. -/
namespace AtlasFrontier.Mega56
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega56.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 52291443) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 54368293) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 56552920) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 58203194) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n,
   Octa.horizon prior3 first_exit3.2.2 n⟩

abbrev finish := walk (ant band) blank 58720256

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (38,66) ∧ finish.heading = .north := by
  rw [tight_endpoint]
  decide +kernel

/-- The compact support is flush with the west and south edges.
Three columns on the east and eleven rows on the north remain empty. -/
theorem empty_margins :
    zeroStrip finish 221 (-233) 3 480 ∧ zeroStrip finish (-272) 236 493 11 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-272,-66) = 1 ∧ finish.symbols (220,7) = 1 ∧
    finish.symbols (127,-233) = 1 ∧ finish.symbols (-14,235) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -272 ∧ 220 < f.west + f.width ∧
    f.south ≤ -233 ∧ 235 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-272,-66) (by rw [west]; decide)).1,
           (h (220,7) (by rw [east]; decide)).2.1,
           (h (127,-233) (by rw [south]; decide)).2.2.1,
           (h (-14,235) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-272,-233,496,480,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    obtain ⟨right,above⟩ := empty_margins
    have east := mt (zeroStrip_sound right z) nz
    have north := mt (zeroStrip_sound above z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -272 ∧ 220 < f.west + f.width ∧
    f.south ≤ -233 ∧ 235 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    493 ≤ f.width ∧ 469 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 496 ≤ f.width ∧ 480 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 1 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-264,-232,480,464,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 512 ≤ p.target.width ∧ 496 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 264) % 16 = 0) (south : (f.south + 232) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -280 ∧ f.south = -248) := by
  have bounds := required_bounds eq
  change 512 ≤ f.width ∧ 496 ≤ f.height ∧ (f.width = 512 → f.height = 496 → _)
  omega

/-- All four horizontal and twelve vertical origins fit inside the replay frame. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 496) (hh : f.height = 480) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -275 ≤ f.west ∧ f.west ≤ -272 ∧ -244 ≤ f.south ∧ f.south ≤ -233) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -275 ≤ f.west ∧ f.west ≤ -272 ∧ -244 ≤ f.south ∧ f.south ≤ -233) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-280,-248,512,496,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (0,0) = 15 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -272 ∧ 220 < f.west + f.width ∧
     f.south ≤ -233 ∧ 235 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-275) (-244) 4 12

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 48 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,496,480,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

/-- All minimum tiled placements obtainable by taking a subrectangle of the
replay frame. Each permits a complete four-bit encoding. -/
theorem nested_origins :
    origins.Nodup ∧ origins.length = 48 ∧
    ∀ z : Cell, z ∈ origins ↔
      let f : Replay.Frame := ⟨z.1,z.2,496,480,4⟩
      Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  dsimp only
  rw [possible,origins,placements_mem]
  change _ ↔ Octa.Repack.contains ⟨-280,-248,512,496,4⟩ _ ∧ _
  simp only [Octa.Repack.contains]
  omega

def box : Replay.Frame := ⟨-272,-233,493,469,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      231217 ≤ f.width*f.height ∧
      (f.width*f.height = 231217 ↔
       f.west = -272 ∧ f.south = -233 ∧ f.width = 493 ∧ f.height = 469) := by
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 1615 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 4192 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 5292 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 5575 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 6217 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 6363 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 6394 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 6544 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 6813 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 6954 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 7182 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 7245 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 7289 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 7158 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 7022 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 7072 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 6892 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 6737 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 6704 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 6619 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 6487 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 6306 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 6084 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 5994 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 5715 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 5263 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 4878 := by decide +kernel
theorem strip27 : Repack.countRows tight reduced 432 16 = 3333 := by decide +kernel
theorem strip28 : Repack.countRows tight reduced 448 16 = 1302 := by decide +kernel
theorem strip29 : Repack.countRows tight reduced 464 16 = 87 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 171328 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0 (Repack.joinCount strip1 strip2))
    (Repack.joinCount (Repack.joinCount strip3 strip4) (Repack.joinCount strip5 strip6)))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip7 strip8) (Repack.joinCount strip9 strip10))
    (Repack.joinCount (Repack.joinCount strip11 strip12) (Repack.joinCount strip13 strip14))))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip15 (Repack.joinCount strip16 strip17))
    (Repack.joinCount (Repack.joinCount strip18 strip19) (Repack.joinCount strip20 strip21)))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip22 strip23) (Repack.joinCount strip24 strip25))
    (Repack.joinCount (Repack.joinCount strip26 strip27) (Repack.joinCount strip28 strip29)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 171328 ∧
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
  (MovingReplay.run grid (ant band) 11 at58712064).get (by decide +kernel)

/-- The final short interval can be certified without a later checkpoint. -/
theorem last : Segment grid (ant band) at58712064 middle 11 :=
  MovingReplay.certify (by decide +kernel)

/-- Cutting the already checked full interval recovers the same checkpoint. -/
theorem both :
    Segment grid (ant band) at58712064 middle 11 ∧
    Segment grid (ant band) middle at58713088 1013 :=
  (ReplayCut.cut part58713088 (by decide) (by decide : 11 ≤ 1024)).2

/-- The independently checked complete and subdivided intervals meet at the
same full trie. The eleven-move boundary is internal to the frame. -/
theorem rejoin :
    MovingReplay.check grid (ant band) middle 1013 at58713088 = true ∧
    MovingReplay.check grid (ant band) middle 1012 at58713088 = false ∧
    middle.cell = (16,53) ∧ middle.heading = .west := by decide +kernel

theorem piece : Segment grid (ant band) at58703872 middle 8203 :=
  Segment.append ((Segment.append (Segment.append (Segment.append part58704896 part58705408) (Segment.append
    part58705920 part58706944)) (Segment.append (Segment.append part58707968 part58708992)
    (Segment.append part58710016 (Segment.append part58711040 part58712064)))))
    both.1

theorem from_blank : Segment grid (ant band) initial middle 58712075 := by
  have lastFrame : Segment grid (ant band) after58203194 at58703872 500678 :=
    (Segment.append (Segment.append (Segment.append (Segment.append block58212352 (Segment.append
    block58228736 block58245120)) (Segment.append (Segment.append block58261504 block58277888)
    (Segment.append block58294272 block58310656))) (Segment.append (Segment.append (Segment.append
    block58327040 block58343424) (Segment.append block58359808 block58376192)) (Segment.append
    (Segment.append block58392576 block58408960) (Segment.append block58425344 block58441728))))
    (Segment.append (Segment.append (Segment.append (Segment.append block58458112 block58474496)
    (Segment.append block58490880 block58507264)) (Segment.append (Segment.append block58523648
    block58540032) (Segment.append block58556416 block58572800))) (Segment.append (Segment.append
    (Segment.append block58589184 block58605568) (Segment.append block58621952 block58638336))
    (Segment.append (Segment.append block58654720 block58671104) (Segment.append block58687488
    block58703872)))))
  exact (lifted3.append lastFrame).append piece

theorem pose : pos (ant band) blank 58712075 = (16,53) ∧
    dir (ant band) blank 58712075 = .west := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i ≤ 58712075 → grid.Inside (pos (ant band) blank i) := by
  intro i hi
  exact replay.from_blank.2 _ (by omega)

end Partial

/-- An explicit representation of the proven endpoint in the entrance window. -/
def widened := Balance.encode Mega56Handoff.grid (decode tight reduced)

theorem widened_endpoint : finish = decode Mega56Handoff.grid widened := by
  have fit := (Balance.encodable_iff Mega56Handoff.grid finish).mp
    ((possible Mega56Handoff.grid).mpr (by decide))
  rw [tight_endpoint] at fit ⊢
  exact (Balance.decode_encode _ _ fit).symm

theorem widened_prefix : Segment Mega56Handoff.grid (ant band) initial widened 58720256 := by
  refine ⟨?_,?_⟩
  · rw [SparseReplay.start]
    exact widened_endpoint
  intro i lt
  rw [SparseReplay.start]
  have bounds := replay.from_blank.2 i lt
  change (⟨-280,-248,512,496,4⟩ : Replay.Frame).Inside _ at bounds
  change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside _
  simp only [Replay.Frame.Inside] at bounds ⊢
  omega

/-- The one remaining obligation to join the two verified pieces. -/
theorem classified_if_bridge
    (bridge : Segment Mega56Handoff.grid (ant band) widened Mega56Handoff.at102367232 43646976) :
    Classified band blank 102375435 208 1 true :=
  Mega56Handoff.classified (widened_prefix.append bridge) (by decide) rfl

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -273} a) ∧
    (¬ ∃ a, finish = decode {box with south := -232} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at52291443 = none ∧
    MovingReplay.run grid1 (ant band) 1 after52291443 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at54368293 = none ∧
    MovingReplay.run grid2 (ant band) 1 after54368293 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at56552920 = none ∧
    MovingReplay.run grid3 (ant band) 1 after56552920 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at58203194 = none ∧
    MovingReplay.run grid (ant band) 1 after58203194 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at52291443 at52291443 = false ∧
    pad1.check at54368293 at54368293 = false ∧
    pad2.check at56552920 at56552920 = true ∧
    pad3.check at58203194 at58203194 = false ∧
    pad3.check at58203194 {after58203194 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid3 (ant band) at58203136 57 at58203194 = false ∧
    MovingReplay.check grid3 (ant band) at58203194 966 at58204160 = false ∧
    MovingReplay.check grid (ant band) after58203194 965 at58204160 = false := by decide +kernel

theorem reject_final :
    let stale := {at58720256 with board := at58720256.board.write 660 (at58719232.board.lookup 660)}
    let missing := {at58720256 with board := at58720256.board.write 497 0}
    MovingReplay.check grid (ant band) at58719232 1024 stale = false ∧
    MovingReplay.check grid (ant band) at58719232 1024 missing = false ∧
    MovingReplay.check grid (ant band) at58719232 1024 {at58720256 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at58719232 1024 {at58720256 with cell := (38,67)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at58720256 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at58720256 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at58720256 {tight with west := -281} reduced = false ∧
    Octa.Repack.check grid at58720256 {tight with south := -249} reduced = false :=
  by decide +kernel

theorem final_pose : at58720256.cell = (38,66) ∧ at58720256.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega56
