import Mega8.LLRRRRLRRLRLRLRR
import Mega8.Compact
import Mega4
import Repack

/-! Five sharp frame horizons. The aligned frame is now minimal among
whole-tile frames. Sixteen row bands determine the nonzero support size. -/
namespace AtlasFrontier.Mega8
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega8.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 4280893) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 5127144) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 6288697) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 6415763) ∧
    (Octa.Fits (ant band) grid4 n ↔ n ≤ 6689230) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n, Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n, Octa.horizon prior3 first_exit3.2.2 n,
   Octa.horizon prior4 first_exit4.2.2 n⟩

abbrev finish := walk (ant band) blank 8388608

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

/-- Two columns on the west, one on the east, and ten rows on the south
are blank. The support reaches the northern edge. -/
theorem empty_margins :
    zeroStrip finish (-136) (-120) 2 256 ∧ zeroStrip finish 119 (-120) 1 256 ∧
    zeroStrip finish (-134) (-120) 253 10 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-134,24) = 1 ∧ finish.symbols (118,31) = 1 ∧
    finish.symbols (8,-110) = 1 ∧ finish.symbols (-4,135) = 2 := by
  rw [tight_endpoint]
  decide +kernel

/-- The support at this instant is distinct from the history of writes. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -134 ∧ 118 < f.west + f.width ∧
    f.south ≤ -110 ∧ 135 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-134,24) (by rw [west]; decide)).1,
           (h (118,31) (by rw [east]; decide)).2.1,
           (h (8,-110) (by rw [south]; decide)).2.2.1,
           (h (-4,135) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change -136 ≤ z.1 ∧ z.1 < 120 ∧ -120 ≤ z.2 ∧ z.2 < 136 at inside
    obtain ⟨left,right,below⟩ := empty_margins
    have w := mt (zeroStrip_sound left z) nz
    have e := mt (zeroStrip_sound right z) nz
    have s := mt (zeroStrip_sound below z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -134 ∧ 118 < f.west + f.width ∧
    f.south ≤ -110 ∧ 135 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    253 ≤ f.width ∧ 246 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 256 ≤ f.width ∧ 256 ≤ f.height
  omega

/-- Two columns of tiles on the west are necessary, and one strip on every other side. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    2 ≤ p.left ∧ 1 ≤ p.right ∧ 1 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-104,-104,208,224,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 256 ≤ p.target.width ∧ 256 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- Four horizontal and eleven vertical origins could hold the endpoint.
Only the existing origin keeps a minimum tiled frame within the aligned one. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 256) (hh : f.height = 256) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -137 ≤ f.west ∧ f.west ≤ -134 ∧ -120 ≤ f.south ∧ f.south ≤ -110) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -136 ∧ f.south = -120) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-136,-120,256,256,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

/- Compare adjacent 16-row bands independently. The dependent offsets of
joinCount require exact adjacency and the conclusion checks the full height. -/
theorem strip0 : Repack.countRows tight reduced 0 16 = 200 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 1685 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 2753 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 3044 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 3180 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 3393 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 3567 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 3576 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 3711 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 3718 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 3582 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 3382 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 3333 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 3081 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 2702 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 1276 := by decide +kernel

theorem strips : Repack.countRows tight reduced 0 tight.height = 46183 :=
  (Repack.joinCount (Repack.joinCount
      (Repack.joinCount (Repack.joinCount strip0 strip1) (Repack.joinCount strip2 strip3))
      (Repack.joinCount (Repack.joinCount strip4 strip5) (Repack.joinCount strip6 strip7))) (Repack.joinCount
      (Repack.joinCount (Repack.joinCount strip8 strip9) (Repack.joinCount strip10 strip11))
      (Repack.joinCount (Repack.joinCount strip12 strip13) (Repack.joinCount strip14 strip15))))

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 46183 ∧
      ∀ z, z ∈ cells ↔ finish.symbols z ≠ 0 := by
  rw [tight_endpoint]
  refine ⟨SnapshotCells.enumerate tight reduced,SnapshotCells.distinct _ _,?_,
    SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length,List.range_eq_range']
  exact strips

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at4280893 = none ∧
    MovingReplay.run grid1 (ant band) 1 after4280893 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at5127144 = none ∧
    MovingReplay.run grid2 (ant band) 1 after5127144 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at6288697 = none ∧
    MovingReplay.run grid3 (ant band) 1 after6288697 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at6415763 = none ∧
    MovingReplay.run grid4 (ant band) 1 after6415763 ≠ none ∧
    MovingReplay.run grid4 (ant band) 1 at6689230 = none ∧
    MovingReplay.run grid (ant band) 1 after6689230 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at4280893 at4280893 = false ∧
    pad1.check at5127144 at5127144 = true ∧
    pad2.check at6288697 at6288697 = false ∧
    pad3.check at6415763 at6415763 = false ∧
    pad4.check at6689230 at6689230 = false ∧
    pad4.check at6689230 {after6689230 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid4 (ant band) at6688768 461 at6689230 = false ∧
    MovingReplay.check grid4 (ant band) at6689230 50 at6689280 = false ∧
    MovingReplay.check grid (ant band) after6689230 49 at6689280 = false := by decide +kernel

theorem reject_final :
    let stale := {at8388608 with board := at8388608.board.write 113 (at8388096.board.lookup 113)}
    let missing := {at8388608 with board := at8388608.board.write 6 0}
    MovingReplay.check grid (ant band) at8388096 512 stale = false ∧
    MovingReplay.check grid (ant band) at8388096 512 missing = false ∧
    MovingReplay.check grid (ant band) at8388096 512 {at8388608 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at8388096 512 {at8388608 with cell := (-112,37)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at8388608 tight {reduced with heading := .north} = false ∧
    Octa.Repack.check grid at8388608 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at8388608 {tight with south := -119} reduced = false :=
  by decide +kernel

theorem final_pose : at8388608.cell = (-112,36) ∧ at8388608.heading = .south :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega8
