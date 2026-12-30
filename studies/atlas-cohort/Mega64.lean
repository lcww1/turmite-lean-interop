import Mega64.LLRRRRLRRLRLRLRR
import Mega64.Compact
import Mega56
import Mega56Handoff
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Two sharp frame horizons and a smaller bridge to the conditional entrance.
Exactly nine of the 54 minimum tiled placements lie inside the replay frame. -/
namespace AtlasFrontier.Mega64
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega64.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 62973989) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 66004867) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n⟩

abbrev finish := walk (ant band) blank 67108864

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (-160,52) ∧ finish.heading = .north := by
  rw [tight_endpoint]
  decide +kernel

/-- The compact support is flush with the west edge.
Eight columns on the east, four rows on the north and one on the south are empty. -/
theorem empty_margins :
    zeroStrip finish 235 (-248) 8 496 ∧
    zeroStrip finish (-285) 244 520 4 ∧ zeroStrip finish (-285) (-248) 520 1 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-285,-65) = 1 ∧ finish.symbols (234,93) = 1 ∧
    finish.symbols (-63,-247) = 1 ∧ finish.symbols (-16,243) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -285 ∧ 234 < f.west + f.width ∧
    f.south ≤ -247 ∧ 243 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-285,-65) (by rw [west]; decide)).1,
           (h (234,93) (by rw [east]; decide)).2.1,
           (h (-63,-247) (by rw [south]; decide)).2.2.1,
           (h (-16,243) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-285,-248,528,496,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    obtain ⟨right,above,below⟩ := empty_margins
    have east := mt (zeroStrip_sound right z) nz
    have north := mt (zeroStrip_sound above z) nz
    have south := mt (zeroStrip_sound below z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -285 ∧ 234 < f.west + f.width ∧
    f.south ≤ -247 ∧ 243 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    520 ≤ f.width ∧ 491 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 528 ≤ f.width ∧ 496 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-280,-248,512,496,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ 544 ≤ p.target.width ∧ 496 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 280) % 16 = 0) (south : (f.south + 248) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -296 ∧ f.south = -248) := by
  have bounds := required_bounds eq
  change 544 ≤ f.width ∧ 496 ≤ f.height ∧ (f.width = 544 → f.height = 496 → _)
  omega

/-- The replay frame fixes the vertical origin of a nested minimum frame.
Without this constraint all six vertical origins are available. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 528) (hh : f.height = 496) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -293 ≤ f.west ∧ f.west ≤ -285 ∧ -252 ≤ f.south ∧ f.south ≤ -247) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -293 ≤ f.west ∧ f.west ≤ -285 ∧ f.south = -248) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-296,-248,544,496,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (-73,-244) = 15 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -285 ∧ 234 < f.west + f.width ∧
     f.south ≤ -247 ∧ 243 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (-73,-244) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-293) (-252) 9 6
def nested := placements (-293) (-248) 9 1

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 54 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,528,496,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

/-- All minimum tiled placements obtainable by taking a subrectangle of the
replay frame. Each permits a complete four-bit encoding. -/
theorem nested_origins :
    nested.Nodup ∧ nested.length = 9 ∧
    ∀ z : Cell, z ∈ nested ↔
      let f : Replay.Frame := ⟨z.1,z.2,528,496,4⟩
      Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  dsimp only
  rw [possible,nested,placements_mem]
  change _ ↔ Octa.Repack.contains ⟨-296,-248,544,496,4⟩ _ ∧ _
  simp only [Octa.Repack.contains]
  omega

def box : Replay.Frame := ⟨-285,-247,520,491,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      255320 ≤ f.width*f.height ∧
      (f.width*f.height = 255320 ↔
       f.west = -285 ∧ f.south = -247 ∧ f.width = 520 ∧ f.height = 491) := by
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 1150 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 3733 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 5193 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 5688 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 6457 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 6641 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 6798 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 6822 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 6992 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 7228 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 7314 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 7627 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 7612 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 7597 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 7584 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 7449 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 7342 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 7224 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 7119 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 7130 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 7135 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 7014 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 6825 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 6531 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 6523 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 6342 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 5906 := by decide +kernel
theorem strip27 : Repack.countRows tight reduced 432 16 = 5551 := by decide +kernel
theorem strip28 : Repack.countRows tight reduced 448 16 = 4476 := by decide +kernel
theorem strip29 : Repack.countRows tight reduced 464 16 = 2287 := by decide +kernel
theorem strip30 : Repack.countRows tight reduced 480 16 = 737 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 190027 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0 (Repack.joinCount
    strip1 strip2)) (Repack.joinCount (Repack.joinCount strip3 strip4) (Repack.joinCount strip5 strip6)))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip7 strip8) (Repack.joinCount strip9 strip10))
    (Repack.joinCount (Repack.joinCount strip11 strip12) (Repack.joinCount strip13 strip14))))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip15 strip16)
    (Repack.joinCount strip17 strip18)) (Repack.joinCount (Repack.joinCount strip19 strip20)
    (Repack.joinCount strip21 strip22))) (Repack.joinCount (Repack.joinCount (Repack.joinCount strip23
    strip24) (Repack.joinCount strip25 strip26)) (Repack.joinCount (Repack.joinCount strip27 strip28)
    (Repack.joinCount strip29 strip30)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 190027 ∧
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
  (MovingReplay.run grid (ant band) 11 at67100672).get (by decide +kernel)

/-- The final short interval can be certified without a later checkpoint. -/
theorem last : Segment grid (ant band) at67100672 middle 11 :=
  MovingReplay.certify (by decide +kernel)

/-- Cutting the already checked full interval recovers the same checkpoint. -/
theorem both :
    Segment grid (ant band) at67100672 middle 11 ∧
    Segment grid (ant band) middle at67101696 1013 :=
  (ReplayCut.cut part67101696 (by decide) (by decide : 11 ≤ 1024)).2

/-- The independently checked complete and subdivided intervals meet at the
same full trie. The eleven-move boundary is internal to the frame. -/
theorem rejoin :
    MovingReplay.check grid (ant band) middle 1013 at67101696 = true ∧
    MovingReplay.check grid (ant band) middle 1012 at67101696 = false ∧
    middle.cell = (-216,89) ∧ middle.heading = .west := by decide +kernel

theorem piece : Segment grid (ant band) at67092480 middle 8203 :=
  Segment.append (Segment.append (Segment.append (Segment.append part67093504 part67094528) (Segment.append part67095552
    part67096576)) (Segment.append (Segment.append part67097600 part67098624) (Segment.append part67099648
    part67100672))) both.1

theorem from_blank : Segment grid (ant band) initial middle 67100683 := by
  have lastFrame : Segment grid (ant band) after66004867 at67092480 1087613 :=
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append
    block66011136 block66027520) (Segment.append block66043904 block66060288)) (Segment.append
    (Segment.append block66076672 block66093056) (Segment.append block66109440 block66125824)))
    (Segment.append (Segment.append (Segment.append block66142208 block66158592) (Segment.append
    block66174976 block66191360)) (Segment.append (Segment.append block66207744 block66224128)
    (Segment.append block66240512 block66256896)))) (Segment.append (Segment.append (Segment.append
    (Segment.append block66273280 block66289664) (Segment.append block66306048 block66322432))
    (Segment.append (Segment.append block66338816 block66355200) (Segment.append block66371584
    block66387968))) (Segment.append (Segment.append (Segment.append block66404352 block66420736)
    (Segment.append block66437120 block66453504)) (Segment.append (Segment.append block66469888
    block66486272) (Segment.append block66502656 (Segment.append block66519040 block66535424))))))
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block66551808
    block66568192) (Segment.append block66584576 block66600960)) (Segment.append (Segment.append
    block66617344 block66633728) (Segment.append block66650112 block66666496))) (Segment.append
    (Segment.append (Segment.append block66682880 block66699264) (Segment.append block66715648
    block66732032)) (Segment.append (Segment.append block66748416 block66764800) (Segment.append
    block66781184 (Segment.append block66797568 block66813952))))) (Segment.append (Segment.append
    (Segment.append (Segment.append block66830336 block66846720) (Segment.append block66863104
    block66879488)) (Segment.append (Segment.append block66895872 block66912256) (Segment.append
    block66928640 block66945024))) (Segment.append (Segment.append (Segment.append block66961408
    block66977792) (Segment.append block66994176 block67010560)) (Segment.append (Segment.append
    block67026944 block67043328) (Segment.append block67059712 (Segment.append block67076096
    block67092480)))))))
  exact (lifted1.append lastFrame).append piece

theorem pose : pos (ant band) blank 67100683 = (-216,89) ∧
    dir (ant band) blank 67100683 = .west := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i ≤ 67100683 → grid.Inside (pos (ant band) blank i) := by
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

theorem widened_prefix : Segment Mega56Handoff.grid (ant band) initial widened 67108864 := by
  refine ⟨?_,?_⟩
  · rw [SparseReplay.start]
    exact widened_endpoint
  intro i lt
  rw [SparseReplay.start]
  have bounds := replay.from_blank.2 i lt
  change (⟨-296,-248,544,496,4⟩ : Replay.Frame).Inside _ at bounds
  change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside _
  simp only [Replay.Frame.Inside] at bounds ⊢
  omega

/-- The new prefix extends the previous widened snapshot by exactly 2²³ moves.
The right endpoint may use a different tile encoding from the replay frame. -/
theorem progress_bridge :
    Segment Mega56Handoff.grid (ant band) Mega56.widened widened 8388608 := by
  have suffix := ReplayCut.suffix (n := 67108864) (t := 58720256)
    widened_prefix (by decide) Mega56.widened_prefix
  exact suffix

/-- Cancel exactly the certified moves from any continuation of the old state.
This equivalence also applies if the final checkpoint uses another trie for the same tape. -/
theorem bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega56.widened a (8388608 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  constructor
  · intro old
    have rest := ReplayCut.suffix old (Nat.le_add_right 8388608 k) progress_bridge
    rwa [Nat.add_sub_cancel_left] at rest
  · exact fun rest => progress_bridge.append rest

/-- The remaining obligation ends at the start of the proven 8,203-move tail. -/
theorem classified_if_bridge
    (bridge : Segment Mega56Handoff.grid (ant band) widened Mega56Handoff.at102367232 35258368) :
    Classified band blank 102375435 208 1 true :=
  Mega56.classified_if_bridge (bridge_iff.mpr bridge)

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -286} a) ∧
    (¬ ∃ a, finish = decode {box with south := -246} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at62973989 = none ∧
    MovingReplay.run grid1 (ant band) 1 after62973989 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at66004867 = none ∧
    MovingReplay.run grid (ant band) 1 after66004867 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at62973989 at62973989 = false ∧
    pad1.check at66004867 at66004867 = false ∧
    pad1.check at66004867 {after66004867 with heading := .west} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid1 (ant band) at66003968 898 at66004867 = false ∧
    MovingReplay.check grid1 (ant band) at66004867 125 at66004992 = false ∧
    MovingReplay.check grid (ant band) after66004867 124 at66004992 = false := by decide +kernel

theorem reject_final :
    let stale := {at67108864 with board := at67108864.board.write 620 (at67107840.board.lookup 620)}
    let missing := {at67108864 with board := at67108864.board.write 722 0}
    MovingReplay.check grid (ant band) at67107840 1024 stale = false ∧
    MovingReplay.check grid (ant band) at67107840 1024 missing = false ∧
    MovingReplay.check grid (ant band) at67107840 1024 {at67108864 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at67107840 1024 {at67108864 with cell := (-160,53)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at67108864 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at67108864 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at67108864 {tight with west := -297} reduced = false ∧
    Octa.Repack.check grid at67108864 {tight with south := -249} reduced = false :=
  by decide +kernel

theorem final_pose : at67108864.cell = (-160,52) ∧ at67108864.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega64
