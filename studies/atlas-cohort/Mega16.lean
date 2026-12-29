import Mega16.LLRRRRLRRLRLRLRR
import Mega16.Compact
import Mega8
import Repack

/-! Nine sharp frame horizons. The final aligned rectangle needs
21 tile columns, but shifting the origin admits exactly 20.
Twenty 16-row bands determine the nonzero support size. -/
namespace AtlasFrontier.Mega16
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega16.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 8589584) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 8895449) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 9090459) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 9518838) ∧
    (Octa.Fits (ant band) grid4 n ↔ n ≤ 11655661) ∧
    (Octa.Fits (ant band) grid5 n ↔ n ≤ 13126051) ∧
    (Octa.Fits (ant band) grid6 n ↔ n ≤ 13420056) ∧
    (Octa.Fits (ant band) grid7 n ↔ n ≤ 13606286) ∧
    (Octa.Fits (ant band) grid8 n ↔ n ≤ 16306905) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n,
   Octa.horizon prior3 first_exit3.2.2 n,
   Octa.horizon prior4 first_exit4.2.2 n,
   Octa.horizon prior5 first_exit5.2.2 n,
   Octa.horizon prior6 first_exit6.2.2 n,
   Octa.horizon prior7 first_exit7.2.2 n,
   Octa.horizon prior8 first_exit8.2.2 n⟩

abbrev finish := walk (ant band) blank 16777216

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

/-- The compact encoding has one empty row at the south and seven at the north.
Both the western and eastern edges contain nonzero phases. -/
theorem empty_margins :
    zeroStrip finish (-172) (-152) 320 1 ∧ zeroStrip finish (-172) 161 320 7 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-172,7) = 1 ∧ finish.symbols (147,104) = 2 ∧
    finish.symbols (-25,-151) = 2 ∧ finish.symbols (-8,160) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -172 ∧ 147 < f.west + f.width ∧
    f.south ≤ -151 ∧ 160 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-172,7) (by rw [west]; decide)).1,
           (h (147,104) (by rw [east]; decide)).2.1,
           (h (-25,-151) (by rw [south]; decide)).2.2.1,
           (h (-8,160) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    simp only [tight,Replay.Frame.Inside] at inside
    obtain ⟨below,above⟩ := empty_margins
    have south := mt (zeroStrip_sound below z) nz
    have north := mt (zeroStrip_sound above z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -172 ∧ 147 < f.west + f.width ∧
    f.south ≤ -151 ∧ 160 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    320 ≤ f.width ∧ 312 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (_width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 320 ≤ f.width ∧ 320 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    3 ≤ p.left ∧ 2 ≤ p.right ∧ 2 ≤ p.below ∧ 2 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-136,-120,256,256,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 336 ≤ p.target.width ∧ 320 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- Nine possible origins can hold the endpoint in a minimum tiled box.
Only the chosen origin keeps a minimum tiled frame within the aligned one. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 320) (hh : f.height = 320) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -172 ∧ -159 ≤ f.south ∧ f.south ≤ -151) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -172 ∧ f.south = -152) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-184,-152,336,320,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

/- Separate kernel checks for disjoint strips. The balanced join uses the
indices in the theorem statements without unfolding the cell counts. -/
theorem strip0 : Repack.countRows tight reduced 0 16 = 1080 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 2735 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 3525 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 3718 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 3953 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 4099 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 4182 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 4267 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 4412 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 4657 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 4613 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 4604 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 4457 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 4315 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 4171 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 4164 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 3996 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 3453 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 2670 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 506 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 73577 := by
  have h := (Repack.joinCount (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip0 strip1) (Repack.joinCount strip2 (Repack.joinCount strip3 strip4)))
    (Repack.joinCount (Repack.joinCount strip5 strip6) (Repack.joinCount strip7 (Repack.joinCount strip8 strip9)))) (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip10 strip11) (Repack.joinCount strip12 (Repack.joinCount strip13 strip14)))
    (Repack.joinCount (Repack.joinCount strip15 strip16) (Repack.joinCount strip17 (Repack.joinCount strip18 strip19)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 73577 ∧
      ∀ z, z ∈ cells ↔ finish.symbols z ≠ 0 := by
  rw [tight_endpoint]
  refine ⟨SnapshotCells.enumerate tight reduced,SnapshotCells.distinct _ _,?_,
    SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length]
  have h := strips
  unfold Repack.countRows at h
  rw [← List.range_eq_range'] at h
  exact h

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at8589584 = none ∧
    MovingReplay.run grid1 (ant band) 1 after8589584 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at8895449 = none ∧
    MovingReplay.run grid2 (ant band) 1 after8895449 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at9090459 = none ∧
    MovingReplay.run grid3 (ant band) 1 after9090459 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at9518838 = none ∧
    MovingReplay.run grid4 (ant band) 1 after9518838 ≠ none ∧
    MovingReplay.run grid4 (ant band) 1 at11655661 = none ∧
    MovingReplay.run grid5 (ant band) 1 after11655661 ≠ none ∧
    MovingReplay.run grid5 (ant band) 1 at13126051 = none ∧
    MovingReplay.run grid6 (ant band) 1 after13126051 ≠ none ∧
    MovingReplay.run grid6 (ant band) 1 at13420056 = none ∧
    MovingReplay.run grid7 (ant band) 1 after13420056 ≠ none ∧
    MovingReplay.run grid7 (ant band) 1 at13606286 = none ∧
    MovingReplay.run grid8 (ant band) 1 after13606286 ≠ none ∧
    MovingReplay.run grid8 (ant band) 1 at16306905 = none ∧
    MovingReplay.run grid (ant band) 1 after16306905 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at8589584 at8589584 = true ∧
    pad1.check at8895449 at8895449 = false ∧
    pad2.check at9090459 at9090459 = false ∧
    pad3.check at9518838 at9518838 = false ∧
    pad4.check at11655661 at11655661 = false ∧
    pad5.check at13126051 at13126051 = false ∧
    pad6.check at13420056 at13420056 = true ∧
    pad7.check at13606286 at13606286 = false ∧
    pad8.check at16306905 at16306905 = false ∧
    pad8.check at16306905 {after16306905 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid8 (ant band) at16306688 216 at16306905 = false ∧
    MovingReplay.check grid8 (ant band) at16306905 295 at16307200 = false ∧
    MovingReplay.check grid (ant band) after16306905 294 at16307200 = false := by decide +kernel

theorem reject_final :
    let stale := {at16777216 with board := at16777216.board.write 90 (at16776704.board.lookup 90)}
    let missing := {at16777216 with board := at16777216.board.write 6 0}
    MovingReplay.check grid (ant band) at16776704 512 stale = false ∧
    MovingReplay.check grid (ant band) at16776704 512 missing = false ∧
    MovingReplay.check grid (ant band) at16776704 512 {at16777216 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at16776704 512 {at16777216 with cell := (-64,-97)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at16777216 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at16777216 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at16777216 {tight with west := -173} reduced = false :=
  by decide +kernel

theorem final_pose : at16777216.cell = (-64,-98) ∧ at16777216.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega16
