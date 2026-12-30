import Mega80.LLRRRRLRRLRLRLRR
import Mega80.Compact
import Mega72
import Mega56Handoff
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Two sharp frame horizons, a split through an actual frame exit, and
cancellation of the new continuation in the common terminal window. -/
namespace AtlasFrontier.Mega80
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega80.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 75583499) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 76135608) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n⟩

abbrev finish := walk (ant band) blank 83886080

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (-130,-206) ∧ finish.heading = .south := by
  rw [tight_endpoint]
  decide +kernel

/-- The compact frame has nine empty columns on the east, seven empty rows
on the north and two empty rows on the south. Check the strips separately. -/
theorem empty_east : zeroStrip finish 250 (-264) 9 544 := by
  rw [tight_endpoint]
  decide +kernel

theorem empty_north : zeroStrip finish (-301) 273 551 7 := by
  rw [tight_endpoint]
  decide +kernel

theorem empty_south : zeroStrip finish (-301) (-264) 551 2 := by
  rw [tight_endpoint]
  decide +kernel

theorem empty_margins :
    zeroStrip finish 250 (-264) 9 544 ∧
    zeroStrip finish (-301) 273 551 7 ∧ zeroStrip finish (-301) (-264) 551 2 :=
  ⟨empty_east,empty_north,empty_south⟩

theorem extremes :
    finish.symbols (-301,-35) = 1 ∧ finish.symbols (249,102) = 1 ∧
    finish.symbols (-60,-262) = 1 ∧ finish.symbols (-67,272) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -301 ∧ 249 < f.west + f.width ∧
    f.south ≤ -262 ∧ 272 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-301,-35) (by rw [west]; decide)).1,
           (h (249,102) (by rw [east]; decide)).2.1,
           (h (-60,-262) (by rw [south]; decide)).2.2.1,
           (h (-67,272) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-301,-264,560,544,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    obtain ⟨right,above,below⟩ := empty_margins
    have east := mt (zeroStrip_sound right z) nz
    have north := mt (zeroStrip_sound above z) nz
    have south := mt (zeroStrip_sound below z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -301 ∧ 249 < f.west + f.width ∧
    f.south ≤ -262 ∧ 272 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    551 ≤ f.width ∧ 535 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 560 ≤ f.width ∧ 544 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.right ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-312,-264,560,528,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ 576 ≤ p.target.width ∧ 544 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 312) % 16 = 0) (south : (f.south + 264) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -312 ∧ f.south = -264) := by
  have bounds := required_bounds eq
  change 576 ≤ f.width ∧ 544 ≤ f.height ∧ (f.width = 576 → f.height = 544 → _)
  omega

/-- The support permits ten independent choices per axis. Restriction to
the replay frame fixes the vertical origin but leaves all ten horizontal choices. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 560) (hh : f.height = 544) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -310 ≤ f.west ∧ f.west ≤ -301 ∧ -271 ≤ f.south ∧ f.south ≤ -262) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -310 ≤ f.west ∧ f.west ≤ -301 ∧ f.south = -264) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-312,-264,576,544,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (-57,-260) = 15 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -301 ∧ 249 < f.west + f.width ∧
     f.south ≤ -262 ∧ 272 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (-57,-260) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-310) (-271) 10 10
def nested := placements (-310) (-264) 10 1

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 100 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,560,544,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

/-- All minimum tiled placements obtainable by taking a subrectangle of the
replay frame. Each permits a complete four-bit encoding. -/
theorem nested_origins :
    nested.Nodup ∧ nested.length = 10 ∧
    ∀ z : Cell, z ∈ nested ↔
      let f : Replay.Frame := ⟨z.1,z.2,560,544,4⟩
      Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  dsimp only
  rw [possible,nested,placements_mem]
  change _ ↔ Octa.Repack.contains ⟨-312,-264,576,544,4⟩ _ ∧ _
  simp only [Octa.Repack.contains]
  omega

/-- Complete criterion for a four-bit encoding inside the replay frame. -/
theorem nested_criterion (f : Replay.Frame) (hw : f.width = 560) (hh : f.height = 544)
    (hb : f.bits = 4) :
    (Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a) ↔
      -310 ≤ f.west ∧ f.west ≤ -301 ∧ f.south = -264 := by
  rw [possible,← exact_support f,hb, and_iff_left (show 4 ≤ 4 by decide)]
  exact (compact_origins f hw hh).2

def box : Replay.Frame := ⟨-301,-262,551,535,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      294785 ≤ f.width*f.height ∧
      (f.width*f.height = 294785 ↔
       f.west = -301 ∧ f.south = -262 ∧ f.width = 551 ∧ f.height = 535) := by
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
Only seven rows and seven columns of the northeast tile lie inside this frame. -/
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 1128 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 3878 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 5461 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 5910 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 6591 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 7039 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 7155 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 7155 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 7322 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 7572 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 7661 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 7880 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 7988 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 7966 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 8154 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 8155 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 8035 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 7870 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 7713 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 7552 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 7490 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 7525 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 7355 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 7257 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 6998 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 6889 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 6852 := by decide +kernel
theorem strip27 : Repack.countRows tight reduced 432 16 = 6739 := by decide +kernel
theorem strip28 : Repack.countRows tight reduced 448 16 = 6427 := by decide +kernel
theorem strip29 : Repack.countRows tight reduced 464 16 = 6002 := by decide +kernel
theorem strip30 : Repack.countRows tight reduced 480 16 = 5548 := by decide +kernel
theorem strip31 : Repack.countRows tight reduced 496 16 = 3680 := by decide +kernel
theorem strip32 : Repack.countRows tight reduced 512 16 = 1689 := by decide +kernel
theorem strip33 : Repack.countRows tight reduced 528 16 = 295 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 218931 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0
    strip1) (Repack.joinCount strip2 strip3)) (Repack.joinCount (Repack.joinCount strip4 strip5)
    (Repack.joinCount strip6 strip7))) (Repack.joinCount (Repack.joinCount (Repack.joinCount strip8 strip9)
    (Repack.joinCount strip10 strip11)) (Repack.joinCount (Repack.joinCount strip12 strip13)
    (Repack.joinCount strip14 (Repack.joinCount strip15 strip16))))) (Repack.joinCount (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip17 strip18) (Repack.joinCount strip19 strip20))
    (Repack.joinCount (Repack.joinCount strip21 strip22) (Repack.joinCount strip23 strip24)))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount strip25 strip26) (Repack.joinCount strip27
    strip28)) (Repack.joinCount (Repack.joinCount strip29 strip30) (Repack.joinCount strip31
    (Repack.joinCount strip32 strip33))))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 218931 ∧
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

/-- The first exit falls exactly eleven moves into a regular interval.
Its remaining 1,013 moves require a different frame. -/
theorem last : Segment grid0 (ant band) at75583488 at75583499 11 :=
  part75583499

theorem both :
    Segment grid0 (ant band) at75583488 at75583499 11 ∧
    Segment grid1 (ant band) after75583499 at75584512 1013 :=
  ⟨last,part75584512⟩

theorem rejoin :
    decode grid1 after75583499 = decode grid0 at75583499 ∧
    MovingReplay.run grid0 (ant band) 1 at75583499 = none ∧
    MovingReplay.check grid1 (ant band) after75583499 1012 at75584512 = false :=
  ⟨Continue.Padding.decode_eq transported0,by decide +kernel⟩

/-- The same 8,203-move length as the supplied terminal tail, here ending
precisely on the boundary where the next departure would fail. -/
theorem piece : Segment grid0 (ant band) at75575296 at75583499 8203 :=
  Segment.append (Segment.append (Segment.append (Segment.append part75576320 part75577344) (Segment.append part75578368
    part75579392)) (Segment.append (Segment.append part75580416 part75581440) (Segment.append part75582464
    part75583488))) both.1

theorem from_blank : Segment grid0 (ant band) initial at75583499 75583499 :=
  prior0

theorem rejoined_prefix : Segment grid1 (ant band) initial at75584512 75584512 :=
  (Continue.Padding.lift_segment from_blank transported0).append both.2

theorem pose : pos (ant band) blank 75583499 = (248,103) ∧
    dir (ant band) blank 75583499 = .east := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i < 75583499 → grid0.Inside (pos (ant band) blank i) :=
  from_blank.from_blank.2

end Partial

/-- An explicit representation of the proven endpoint in the entrance window. -/
def widened := Balance.encode Mega56Handoff.grid (decode tight reduced)

theorem widened_endpoint : finish = decode Mega56Handoff.grid widened := by
  have fit := (Balance.encodable_iff Mega56Handoff.grid finish).mp
    ((possible Mega56Handoff.grid).mpr (by decide))
  rw [tight_endpoint] at fit ⊢
  exact (Balance.decode_encode _ _ fit).symm

theorem widened_prefix : Segment Mega56Handoff.grid (ant band) initial widened 83886080 := by
  refine ⟨?_,?_⟩
  · rw [SparseReplay.start]
    exact widened_endpoint
  intro i lt
  rw [SparseReplay.start]
  have bounds := replay.from_blank.2 i lt
  change (⟨-312,-264,576,544,4⟩ : Replay.Frame).Inside _ at bounds
  change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside _
  simp only [Replay.Frame.Inside] at bounds ⊢
  omega

/-- The new prefix extends the previous widened snapshot by exactly 2²³ moves.
The right endpoint may use a different tile encoding from the replay frame. -/
theorem progress_bridge :
    Segment Mega56Handoff.grid (ant band) Mega72.widened widened 8388608 := by
  have suffix := ReplayCut.suffix (n := 83886080) (t := 75497472)
    widened_prefix (by decide) Mega72.widened_prefix
  exact suffix

/-- Cancel exactly the certified moves from any continuation of the old state.
This equivalence also applies if the final checkpoint uses another trie for the same tape. -/
theorem bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega72.widened a (8388608 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  constructor
  · intro old
    have rest := ReplayCut.suffix old (Nat.le_add_right 8388608 k) progress_bridge
    rwa [Nat.add_sub_cancel_left] at rest
  · exact fun rest => progress_bridge.append rest

/-- Composing three cancellations removes 25,165,824 moves from the bridge
originally stated at clock 58,720,256. The target and residual length are arbitrary. -/
theorem combined_bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega56.widened a (25165824 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  rw [show 25165824 + k = 16777216 + (8388608 + k) by omega]
  exact Mega72.combined_bridge_iff.trans bridge_iff

/-- The remaining obligation ends at the start of the proven 8,203-move tail. -/
theorem classified_if_bridge
    (bridge : Segment Mega56Handoff.grid (ant band) widened Mega56Handoff.at102367232 18481152) :
    Classified band blank 102375435 208 1 true :=
  Mega72.classified_if_bridge (bridge_iff.mpr bridge)

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -302} a) ∧
    (¬ ∃ a, finish = decode {box with south := -261} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at75583499 = none ∧
    MovingReplay.run grid1 (ant band) 1 after75583499 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at76135608 = none ∧
    MovingReplay.run grid (ant band) 1 after76135608 ≠ none :=
  by decide +kernel

/-- North-only padding preserves the keys. Growing the frame east changes
the row stride and requires reindexing. An altered heading is rejected. -/
theorem reject_transfers :
    pad0.check at75583499 at75583499 = false ∧
    pad1.check at76135608 at76135608 = true ∧
    pad1.check at76135608 {after76135608 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid1 (ant band) at76135424 183 at76135608 = false ∧
    MovingReplay.check grid1 (ant band) at76135608 840 at76136448 = false ∧
    MovingReplay.check grid (ant band) after76135608 839 at76136448 = false := by decide +kernel

theorem reject_final :
    let stale := {at83886080 with board := at83886080.board.write 118 (at83885056.board.lookup 118)}
    let missing := {at83886080 with board := at83886080.board.write 119 0}
    MovingReplay.check grid (ant band) at83885056 1024 stale = false ∧
    MovingReplay.check grid (ant band) at83885056 1024 missing = false ∧
    MovingReplay.check grid (ant band) at83885056 1024 {at83886080 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at83885056 1024 {at83886080 with cell := (-130,-205)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at83886080 tight {reduced with heading := .north} = false ∧
    Octa.Repack.check grid at83886080 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at83886080 {tight with west := -313} reduced = false ∧
    Octa.Repack.check grid at83886080 {tight with south := -265} reduced = false :=
  by decide +kernel

theorem final_pose : at83886080.cell = (-130,-206) ∧ at83886080.heading = .south :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega80
