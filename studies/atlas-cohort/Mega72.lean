import Mega72.LLRRRRLRRLRLRLRR
import Mega72.Compact
import Mega64
import Mega56Handoff
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Three sharp frame horizons and a shorter bridge to the conditional entrance.
Exactly one of the fourteen minimum tiled placements lies inside the replay frame. -/
namespace AtlasFrontier.Mega72
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega72.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 68950474) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 69948928) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 74379017) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n⟩

abbrev finish := walk (ant band) blank 75497472

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (8,86) ∧ finish.heading = .north := by
  rw [tight_endpoint]
  decide +kernel

/-- The support touches both horizontal extremes of the compact frame.
One row at the north edge and twelve rows at the south edge are empty. -/
theorem empty_margins :
    zeroStrip finish (-299) 263 544 1 ∧ zeroStrip finish (-299) (-264) 544 12 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-299,-25) = 1 ∧ finish.symbols (244,95) = 1 ∧
    finish.symbols (-74,-252) = 1 ∧ finish.symbols (-65,262) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -299 ∧ 244 < f.west + f.width ∧
    f.south ≤ -252 ∧ 262 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-299,-25) (by rw [west]; decide)).1,
           (h (244,95) (by rw [east]; decide)).2.1,
           (h (-74,-252) (by rw [south]; decide)).2.2.1,
           (h (-65,262) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-299,-264,544,528,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    obtain ⟨above,below⟩ := empty_margins
    have north := mt (zeroStrip_sound above z) nz
    have south := mt (zeroStrip_sound below z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -299 ∧ 244 < f.west + f.width ∧
    f.south ≤ -252 ∧ 262 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    544 ≤ f.width ∧ 515 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 544 ≤ f.width ∧ 528 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-296,-248,544,496,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ 560 ≤ p.target.width ∧ 528 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 296) % 16 = 0) (south : (f.south + 248) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -312 ∧ f.south = -264) := by
  have bounds := required_bounds eq
  change 560 ≤ f.width ∧ 528 ≤ f.height ∧ (f.width = 560 → f.height = 528 → _)
  omega

/-- The support fixes the horizontal origin of a minimum frame. The replay
frame imposes one additional constraint, fixing the vertical origin. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 544) (hh : f.height = 528) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -299 ∧ -265 ≤ f.south ∧ f.south ≤ -252) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -299 ∧ f.south = -264) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-312,-264,560,528,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (-67,-249) = 15 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -299 ∧ 244 < f.west + f.width ∧
     f.south ≤ -252 ∧ 262 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (-67,-249) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-299) (-265) 1 14
def nested := placements (-299) (-264) 1 1

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 14 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,544,528,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

/-- All minimum tiled placements obtainable by taking a subrectangle of the
replay frame. Each permits a complete four-bit encoding. -/
theorem nested_origins :
    nested.Nodup ∧ nested.length = 1 ∧
    ∀ z : Cell, z ∈ nested ↔
      let f : Replay.Frame := ⟨z.1,z.2,544,528,4⟩
      Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  dsimp only
  rw [possible,nested,placements_mem]
  change _ ↔ Octa.Repack.contains ⟨-312,-264,560,528,4⟩ _ ∧ _
  simp only [Octa.Repack.contains]
  omega

/-- Repacking inside the replay frame leaves no choice of origin.
The selected compact placement realizes that unique possibility. -/
theorem unique_nested (f : Replay.Frame) (hw : f.width = 544) (hh : f.height = 528)
    (hb : f.bits = 4) :
    (Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a) ↔ f = tight := by
  constructor
  · rintro ⟨inside,a,h⟩
    have span := (exact_support f).mpr (required_bounds h)
    obtain ⟨x,y⟩ := (compact_origins f hw hh).2.mp ⟨inside,span⟩
    cases f
    simp only [tight,Replay.Frame.mk.injEq]
    exact ⟨x,y,hw,hh,hb⟩
  · rintro rfl
    exact ⟨by decide,reduced,tight_endpoint⟩

def box : Replay.Frame := ⟨-299,-252,544,515,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      280160 ≤ f.width*f.height ∧
      (f.width*f.height = 280160 ↔
       f.west = -299 ∧ f.south = -252 ∧ f.width = 544 ∧ f.height = 515) := by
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
Only three rows of the last row of tiles belong to this frame. -/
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 160 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 2324 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 4426 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 5502 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 5962 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 6746 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 6909 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 6962 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 7038 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 7298 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 7448 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 7608 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 7809 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 7717 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 7930 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 7987 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 7764 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 7618 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 7453 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 7305 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 7325 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 7425 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 7352 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 7065 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 6719 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 6768 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 6653 := by decide +kernel
theorem strip27 : Repack.countRows tight reduced 432 16 = 6560 := by decide +kernel
theorem strip28 : Repack.countRows tight reduced 448 16 = 5999 := by decide +kernel
theorem strip29 : Repack.countRows tight reduced 464 16 = 5512 := by decide +kernel
theorem strip30 : Repack.countRows tight reduced 480 16 = 4184 := by decide +kernel
theorem strip31 : Repack.countRows tight reduced 496 16 = 1813 := by decide +kernel
theorem strip32 : Repack.countRows tight reduced 512 16 = 684 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 204025 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0
    strip1) (Repack.joinCount strip2 strip3)) (Repack.joinCount (Repack.joinCount strip4 strip5)
    (Repack.joinCount strip6 strip7))) (Repack.joinCount (Repack.joinCount (Repack.joinCount strip8 strip9)
    (Repack.joinCount strip10 strip11)) (Repack.joinCount (Repack.joinCount strip12 strip13)
    (Repack.joinCount strip14 strip15)))) (Repack.joinCount (Repack.joinCount (Repack.joinCount
    (Repack.joinCount strip16 strip17) (Repack.joinCount strip18 strip19)) (Repack.joinCount
    (Repack.joinCount strip20 strip21) (Repack.joinCount strip22 strip23))) (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip24 strip25) (Repack.joinCount strip26 strip27))
    (Repack.joinCount (Repack.joinCount strip28 strip29) (Repack.joinCount strip30 (Repack.joinCount strip31
    strip32))))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 204025 ∧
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
  (MovingReplay.run grid (ant band) 11 at75489280).get (by decide +kernel)

/-- The final short interval can be certified without a later checkpoint. -/
theorem last : Segment grid (ant band) at75489280 middle 11 :=
  MovingReplay.certify (by decide +kernel)

/-- Cutting the already checked full interval recovers the same checkpoint. -/
theorem both :
    Segment grid (ant band) at75489280 middle 11 ∧
    Segment grid (ant band) middle at75490304 1013 :=
  (ReplayCut.cut part75490304 (by decide) (by decide : 11 ≤ 1024)).2

/-- The independently checked complete and subdivided intervals meet at the
same full trie. The eleven-move boundary is internal to the frame. -/
theorem rejoin :
    MovingReplay.check grid (ant band) middle 1013 at75490304 = true ∧
    MovingReplay.check grid (ant band) middle 1012 at75490304 = false ∧
    middle.cell = (54,177) ∧ middle.heading = .west := by decide +kernel

theorem piece : Segment grid (ant band) at75481088 middle 8203 :=
  Segment.append (Segment.append (Segment.append (Segment.append part75482112 part75483136) (Segment.append part75484160
    part75485184)) (Segment.append (Segment.append part75486208 part75487232) (Segment.append part75488256
    part75489280))) both.1

theorem from_blank : Segment grid (ant band) initial middle 75489291 := by
  have lastFrame : Segment grid (ant band) after74379017 at75481088 1102071 :=
    (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append
    block74383360 block74399744) (Segment.append block74416128 block74432512)) (Segment.append
    (Segment.append block74448896 block74465280) (Segment.append block74481664 block74498048)))
    (Segment.append (Segment.append (Segment.append block74514432 block74530816) (Segment.append
    block74547200 block74563584)) (Segment.append (Segment.append block74579968 block74596352)
    (Segment.append block74612736 (Segment.append block74629120 block74645504))))) (Segment.append
    (Segment.append (Segment.append (Segment.append block74661888 block74678272) (Segment.append
    block74694656 block74711040)) (Segment.append (Segment.append block74727424 block74743808)
    (Segment.append block74760192 block74776576))) (Segment.append (Segment.append (Segment.append
    block74792960 block74809344) (Segment.append block74825728 block74842112)) (Segment.append
    (Segment.append block74858496 block74874880) (Segment.append block74891264 (Segment.append block74907648
    block74924032)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append
    block74940416 block74956800) (Segment.append block74973184 block74989568)) (Segment.append
    (Segment.append block75005952 block75022336) (Segment.append block75038720 block75055104)))
    (Segment.append (Segment.append (Segment.append block75071488 block75087872) (Segment.append
    block75104256 block75120640)) (Segment.append (Segment.append block75137024 block75153408)
    (Segment.append block75169792 (Segment.append block75186176 block75202560))))) (Segment.append
    (Segment.append (Segment.append (Segment.append block75218944 block75235328) (Segment.append
    block75251712 block75268096)) (Segment.append (Segment.append block75284480 block75300864)
    (Segment.append block75317248 block75333632))) (Segment.append (Segment.append (Segment.append
    block75350016 block75366400) (Segment.append block75382784 block75399168)) (Segment.append
    (Segment.append block75415552 block75431936) (Segment.append block75448320 (Segment.append block75464704
    block75481088)))))))
  exact (lifted2.append lastFrame).append piece

theorem pose : pos (ant band) blank 75489291 = (54,177) ∧
    dir (ant band) blank 75489291 = .west := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i ≤ 75489291 → grid.Inside (pos (ant band) blank i) := by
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

theorem widened_prefix : Segment Mega56Handoff.grid (ant band) initial widened 75497472 := by
  refine ⟨?_,?_⟩
  · rw [SparseReplay.start]
    exact widened_endpoint
  intro i lt
  rw [SparseReplay.start]
  have bounds := replay.from_blank.2 i lt
  change (⟨-312,-264,560,528,4⟩ : Replay.Frame).Inside _ at bounds
  change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside _
  simp only [Replay.Frame.Inside] at bounds ⊢
  omega

/-- The new prefix extends the previous widened snapshot by exactly 2²³ moves.
The right endpoint may use a different tile encoding from the replay frame. -/
theorem progress_bridge :
    Segment Mega56Handoff.grid (ant band) Mega64.widened widened 8388608 := by
  have suffix := ReplayCut.suffix (n := 75497472) (t := 67108864)
    widened_prefix (by decide) Mega64.widened_prefix
  exact suffix

/-- Cancel exactly the certified moves from any continuation of the old state.
This equivalence also applies if the final checkpoint uses another trie for the same tape. -/
theorem bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega64.widened a (8388608 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  constructor
  · intro old
    have rest := ReplayCut.suffix old (Nat.le_add_right 8388608 k) progress_bridge
    rwa [Nat.add_sub_cancel_left] at rest
  · exact fun rest => progress_bridge.append rest

/-- Composing the last two cancellations removes 2²⁴ moves from the bridge
originally stated at clock 58,720,256. The target and residual length are arbitrary. -/
theorem combined_bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega56.widened a (16777216 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  rw [show 16777216 + k = 8388608 + (8388608 + k) by omega]
  exact Mega64.bridge_iff.trans bridge_iff

/-- The remaining obligation ends at the start of the proven 8,203-move tail. -/
theorem classified_if_bridge
    (bridge : Segment Mega56Handoff.grid (ant band) widened Mega56Handoff.at102367232 26869760) :
    Classified band blank 102375435 208 1 true :=
  Mega64.classified_if_bridge (bridge_iff.mpr bridge)

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -300} a) ∧
    (¬ ∃ a, finish = decode {box with south := -251} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at68950474 = none ∧
    MovingReplay.run grid1 (ant band) 1 after68950474 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at69948928 = none ∧
    MovingReplay.run grid2 (ant band) 1 after69948928 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at74379017 = none ∧
    MovingReplay.run grid (ant band) 1 after74379017 ≠ none :=
  by decide +kernel

/-- North-only padding preserves tile keys. The south and west changes
require reindexing, and any change of heading invalidates the transfer. -/
theorem reject_transfers :
    pad0.check at68950474 at68950474 = false ∧
    pad1.check at69948928 at69948928 = true ∧
    pad2.check at74379017 at74379017 = false ∧
    pad2.check at74379017 {after74379017 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid2 (ant band) at74378240 776 at74379017 = false ∧
    MovingReplay.check grid2 (ant band) at74379017 247 at74379264 = false ∧
    MovingReplay.check grid (ant band) after74379017 246 at74379264 = false := by decide +kernel

theorem reject_final :
    let stale := {at75497472 with board := at75497472.board.write 755 (at75496448.board.lookup 755)}
    let missing := {at75497472 with board := at75497472.board.write 789 0}
    MovingReplay.check grid (ant band) at75496448 1024 stale = false ∧
    MovingReplay.check grid (ant band) at75496448 1024 missing = false ∧
    MovingReplay.check grid (ant band) at75496448 1024 {at75497472 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at75496448 1024 {at75497472 with cell := (8,87)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at75497472 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at75497472 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at75497472 {tight with west := -313} reduced = false ∧
    Octa.Repack.check grid at75497472 {tight with south := -265} reduced = false :=
  by decide +kernel

theorem final_pose : at75497472.cell = (8,86) ∧ at75497472.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega72
