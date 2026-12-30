import Mega88.LLRRRRLRRLRLRLRR
import Mega88.Compact
import Mega80
import Mega56Handoff
import TurmiteInterop.ReplayCut
import Balance.Encode
import Repack

/-! Two first exits force storage beyond the terminal window. The guarded
replay bounds the actual departures independently of storage, so the original
terminal snapshot and conditional entrance theorem remain usable. -/
namespace AtlasFrontier.Mega88
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega88.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 85387438) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 91457295) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n⟩

abbrev finish := walk (ant band) blank 92274688

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (-12,-26) ∧ finish.heading = .north := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-309,-25) = 2 ∧ finish.symbols (266,165) = 1 ∧
    finish.symbols (-46,-266) = 1 ∧ finish.symbols (-62,277) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -309 ∧ 266 < f.west + f.width ∧
    f.south ≤ -266 ∧ 277 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-309,-25) (by rw [west]; decide)).1,
           (h (266,165) (by rw [east]; decide)).2.1,
           (h (-46,-266) (by rw [south]; decide)).2.2.1,
           (h (-62,277) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-309,-266,576,544,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -309 ∧ 266 < f.west + f.width ∧
    f.south ≤ -266 ∧ 277 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    576 ≤ f.width ∧ 544 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (_width : f.width % 16 = 0) (_height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  exact minimum_size eq

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.right ∧ 1 ≤ p.below ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-312,-264,576,544,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ 592 ≤ p.target.width ∧ 560 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 312) % 16 = 0) (south : (f.south + 264) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -312 ∧ f.south = -280) := by
  have bounds := required_bounds eq
  change 592 ≤ f.width ∧ 560 ≤ f.height ∧ (f.width = 592 → f.height = 560 → _)
  omega

/-- Both support dimensions are exact multiples of the tile size. The
logical and whole-tile minima therefore have the same unique origin. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 576) (hh : f.height = 544) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -309 ∧ f.south = -266) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -309 ∧ f.south = -266) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-312,-280,592,560,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (-70,-262) = 15 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -309 ∧ 266 < f.west + f.width ∧
     f.south ≤ -266 ∧ 277 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (-70,-262) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

open Mega32 (placements placements_mem placements_nodup placements_length)
def origins := placements (-309) (-266) 1 1
def nested := origins

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 1 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,576,544,4⟩ a := by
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
      let f : Replay.Frame := ⟨z.1,z.2,576,544,4⟩
      Octa.Repack.contains grid f ∧ ∃ a, finish = decode f a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  dsimp only
  rw [possible,nested,origins,placements_mem]
  change _ ↔ Octa.Repack.contains ⟨-312,-280,592,560,4⟩ _ ∧ _
  simp only [Octa.Repack.contains]
  omega

/-- Every four-bit frame of minimum area that admits an encoding coincides
with the supplied compact frame. -/
theorem unique_placement (f : Replay.Frame) (hw : f.width = 576) (hh : f.height = 544)
    (hb : f.bits = 4) :
    (∃ a, finish = decode f a) ↔ f = tight := by
  constructor
  · rintro ⟨a,h⟩
    have span := (exact_support f).mpr (required_bounds h)
    obtain ⟨x,y⟩ := (compact_origins f hw hh).1.mp span
    cases f
    simp only [tight,Replay.Frame.mk.injEq]
    exact ⟨x,y,hw,hh,hb⟩
  · rintro rfl
    exact ⟨reduced,tight_endpoint⟩

def box : Replay.Frame := ⟨-309,-266,576,544,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      313344 ≤ f.width*f.height ∧
      (f.width*f.height = 313344 ↔
       f.west = -309 ∧ f.south = -266 ∧ f.width = 576 ∧ f.height = 544) := by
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
All 36 by 34 tiles are whole. -/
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 1862 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 4474 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 5796 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 6806 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 7096 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 7365 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 7427 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 7457 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 7671 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 7843 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 7827 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 8048 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 8220 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 8292 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 8381 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 8338 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 8240 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 8173 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 8116 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 7888 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 7699 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 7790 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 7823 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 7641 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 7490 := by decide +kernel
theorem strip25 : Repack.countRows tight reduced 400 16 = 7260 := by decide +kernel
theorem strip26 : Repack.countRows tight reduced 416 16 = 7236 := by decide +kernel
theorem strip27 : Repack.countRows tight reduced 432 16 = 7373 := by decide +kernel
theorem strip28 : Repack.countRows tight reduced 448 16 = 6955 := by decide +kernel
theorem strip29 : Repack.countRows tight reduced 464 16 = 6619 := by decide +kernel
theorem strip30 : Repack.countRows tight reduced 480 16 = 6021 := by decide +kernel
theorem strip31 : Repack.countRows tight reduced 496 16 = 5071 := by decide +kernel
theorem strip32 : Repack.countRows tight reduced 512 16 = 2511 := by decide +kernel
theorem strip33 : Repack.countRows tight reduced 528 16 = 1106 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 233915 := by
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
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 233915 ∧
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

/-- The first exit falls 174 moves into a regular interval. Reindexing
is necessary before the remaining 850 departures. -/
theorem last : Segment grid0 (ant band) at85387264 at85387438 174 :=
  part85387438

theorem both :
    Segment grid0 (ant band) at85387264 at85387438 174 ∧
    Guarded window88 grid1 (ant band) after85387438 at85388288 850 :=
  ⟨last,part85388288⟩

theorem rejoin :
    decode grid1 after85387438 = decode grid0 at85387438 ∧
    MovingReplay.run grid0 (ant band) 1 at85387438 = none ∧
    Guarded.check window88 grid1 (ant band) after85387438 849 at85388288 = false :=
  ⟨Continue.Padding.decode_eq transported0,by decide +kernel⟩

theorem piece : Segment grid0 (ant band) at85379072 at85387438 8366 :=
  Segment.append (Segment.append (Segment.append (Segment.append part85380096 part85381120) (Segment.append part85382144
    part85383168)) (Segment.append (Segment.append part85384192 part85385216) (Segment.append part85386240
    part85387264))) both.1

theorem from_blank : Segment grid0 (ant band) initial at85387438 85387438 :=
  prior0

theorem rejoined_prefix : Segment grid1 (ant band) initial at85388288 85388288 :=
  (Continue.Padding.lift_segment from_blank transported0).append both.2.segment

theorem pose : pos (ant band) blank 85387438 = (-67,-265) ∧
    dir (ant band) blank 85387438 = .south := by
  unfold pos dir
  rw [from_blank.from_blank.1]
  decide +kernel

theorem no_exit : ∀ i, i < 85387438 → grid0.Inside (pos (ant band) blank i) :=
  from_blank.from_blank.2

end Partial

/-- An explicit representation of the proven endpoint in the entrance window. -/
def widened := Balance.encode Mega56Handoff.grid (decode tight reduced)

theorem widened_endpoint : finish = decode Mega56Handoff.grid widened := by
  have fit := (Balance.encodable_iff Mega56Handoff.grid finish).mp
    ((possible Mega56Handoff.grid).mpr (by decide))
  rw [tight_endpoint] at fit ⊢
  exact (Balance.decode_encode _ _ fit).symm

/-- Storage extends five rows south and two columns east of the terminal
window. These coordinates witness the failure of simple frame inclusion. -/
theorem overhang :
    grid.Inside (0,-280) ∧ ¬ window88.Inside (0,-280) ∧
    grid.Inside (279,0) ∧ ¬ window88.Inside (279,0) := by decide

/-- Inclusion suffices through the first exit. On the two subsequent
frames every actual departure carries an independent window check. -/
theorem physical_bound : ∀ i, i < 92274688 → Mega56Handoff.grid.Inside (pos (ant band) blank i) := by
  have early : ∀ i, i < 85387438 → window88.Inside (pos (ant band) blank i) := by
    intro i hi
    have bounds := prior0.from_blank.2 i hi
    change (⟨-312,-264,576,544,4⟩ : Replay.Frame).Inside _ at bounds
    simp only [window88,Replay.Frame.Inside] at bounds ⊢
    omega
  have middle := Guarded.extend lifted0 early continuation1
  exact Guarded.extend lifted1 middle continuation2

theorem widened_prefix : Segment Mega56Handoff.grid (ant band) initial widened 92274688 := by
  refine ⟨?_,?_⟩
  · rw [SparseReplay.start]
    exact widened_endpoint
  rw [SparseReplay.start]
  exact physical_bound

/-- The new prefix extends the previous widened snapshot by exactly 2²³ moves.
The right endpoint may use a different tile encoding from the replay frame. -/
theorem progress_bridge :
    Segment Mega56Handoff.grid (ant band) Mega80.widened widened 8388608 := by
  have suffix := ReplayCut.suffix (n := 92274688) (t := 83886080)
    widened_prefix (by decide) Mega80.widened_prefix
  exact suffix

/-- Cancel exactly the certified moves from any continuation of the old state.
This equivalence also applies if the final checkpoint uses another trie for the same tape. -/
theorem bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega80.widened a (8388608 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  constructor
  · intro old
    have rest := ReplayCut.suffix old (Nat.le_add_right 8388608 k) progress_bridge
    rwa [Nat.add_sub_cancel_left] at rest
  · exact fun rest => progress_bridge.append rest

/-- Composing four cancellations removes 33,554,432 moves from the bridge
originally stated at clock 58,720,256. The target and residual length are arbitrary. -/
theorem combined_bridge_iff {a : Snapshot} {k : Nat} :
    Segment Mega56Handoff.grid (ant band) Mega56.widened a (33554432 + k) ↔
    Segment Mega56Handoff.grid (ant band) widened a k := by
  rw [show 33554432 + k = 25165824 + (8388608 + k) by omega]
  exact Mega80.combined_bridge_iff.trans bridge_iff

/-- The remaining obligation ends at the start of the proven 8,203-move tail. -/
theorem classified_if_bridge
    (bridge : Segment Mega56Handoff.grid (ant band) widened Mega56Handoff.at102367232 10092544) :
    Classified band blank 102375435 208 1 true :=
  Mega80.classified_if_bridge (bridge_iff.mpr bridge)

namespace Tests

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -310} a) ∧
    (¬ ∃ a, finish = decode {box with south := -265} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at85387438 = none ∧
    MovingReplay.run grid1 (ant band) 1 after85387438 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at91457295 = none ∧
    MovingReplay.run grid (ant band) 1 after91457295 ≠ none :=
  by decide +kernel

/-- Both transfers alter tile addresses, and a change of heading is rejected. -/
theorem reject_transfers :
    pad0.check at85387438 at85387438 = false ∧
    pad1.check at91457295 at91457295 = false ∧
    pad1.check at91457295 {after91457295 with heading := .west} = false :=
  by decide +kernel

/-- A storage-only check accepts this departure, but the physical guard rejects
it. Stopping without a departure at the same point is allowed. -/
theorem reject_guard :
    let a := {initial with cell := (279,0)}
    MovingReplay.run grid (ant band) 1 a ≠ none ∧
    Guarded.loop window88 grid (ant band) 1 (MovingReplay.Cursor.start a) = none ∧
    Guarded.check window88 grid (ant band) a 0 a = true := by decide +kernel

theorem reject_split :
    MovingReplay.check grid1 (ant band) at91456512 782 at91457295 = false ∧
    MovingReplay.check grid1 (ant band) at91457295 241 at91457536 = false ∧
    MovingReplay.check grid (ant band) after91457295 240 at91457536 = false := by decide +kernel

theorem reject_final :
    let stale := {at92274688 with board := at92274688.board.write 572 (at92273664.board.lookup 572)}
    let missing := {at92274688 with board := at92274688.board.write 573 0}
    MovingReplay.check grid (ant band) at92273664 1024 stale = false ∧
    MovingReplay.check grid (ant band) at92273664 1024 missing = false ∧
    MovingReplay.check grid (ant band) at92273664 1024 {at92274688 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at92273664 1024 {at92274688 with cell := (-12,-25)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at92274688 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at92274688 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at92274688 {tight with west := -313} reduced = false ∧
    Octa.Repack.check grid at92274688 {tight with south := -281} reduced = false :=
  by decide +kernel

theorem final_pose : at92274688.cell = (-12,-26) ∧ at92274688.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega88
