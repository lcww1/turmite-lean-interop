import Mega4.LLRRRRLRRLRLRLRR
import Mega4.Compact
import Mega2

/-! Five sharp frame horizons, the complete range of compact origins
and an exact count of nonzero cells on the endpoint tape. -/
namespace AtlasFrontier.SnapshotCells
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- List the nonzero cells of a decoded sparse snapshot in row-major order.
This is the support of the physical tape, independent of unused trie keys. -/
def enumerate (f : Replay.Frame) (a : Snapshot) : List Cell :=
  ((List.range f.height).flatMap fun (j : Nat) =>
    (List.range f.width).map fun (i : Nat) => (f.west+i,f.south+j)).filter
      fun z => decide ((decode f a).symbols z ≠ 0)

theorem mem (f : Replay.Frame) (a : Snapshot) (z : Cell) :
    z ∈ enumerate f a ↔ (decode f a).symbols z ≠ 0 := by
  rw [enumerate,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun nz => ⟨?_,nz⟩⟩
  have inside : f.Inside z := by
    by_cases h : f.Inside z
    · exact h
    exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
  unfold Replay.Frame.Inside at inside
  apply List.mem_flatMap.mpr
  refine ⟨(z.2-f.south).toNat,List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨(z.1-f.west).toNat,List.mem_range.mpr (by omega),by ext <;> simp <;> omega⟩

theorem distinct (f : Replay.Frame) (a : Snapshot) : (enumerate f a).Nodup := by
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i k ne eq
    simp at eq
    omega
  · apply List.Pairwise.imp _ List.nodup_range
    intro j l ne x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    simp at eq
    omega

theorem length (f : Replay.Frame) (a : Snapshot) :
    (enumerate f a).length =
    ((List.range f.height).map fun (j : Nat) =>
      (List.range f.width).countP fun (i : Nat) =>
        decide ((decode f a).symbols (f.west+i,f.south+j) ≠ 0)).sum := by
  simp only [enumerate,← List.countP_eq_length_filter,List.countP_flatMap,Function.comp_def,
    List.countP_map]

end AtlasFrontier.SnapshotCells

namespace AtlasFrontier.Mega4
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega4.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 2207818) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 2515517) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 2686879) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 3438112) ∧
    (Octa.Fits (ant band) grid4 n ↔ n ≤ 3492374) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n, Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n, Octa.horizon prior3 first_exit3.2.2 n,
   Octa.horizon prior4 first_exit4.2.2 n⟩

abbrev finish := walk (ant band) blank 4194304

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

/-- The compact encoding has seven empty columns on the east and
three empty rows on the north, with the upper-right corner counted once. -/
theorem empty_margins :
    zeroStrip finish 97 (-92) 7 208 ∧ zeroStrip finish (-104) 113 201 3 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-104,-22) = 1 ∧ finish.symbols (96,17) = 2 ∧
    finish.symbols (-12,-92) = 1 ∧ finish.symbols (-1,112) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- The support at this instant is distinct from the history of writes. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -104 ∧ 96 < f.west + f.width ∧
    f.south ≤ -92 ∧ 112 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-104,-22) (by rw [west]; decide)).1,
           (h (96,17) (by rw [east]; decide)).2.1,
           (h (-12,-92) (by rw [south]; decide)).2.2.1,
           (h (-1,112) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    simp only [tight,Replay.Frame.Inside] at inside
    obtain ⟨east,north⟩ := empty_margins
    have e := mt (zeroStrip_sound east z) nz
    have n := mt (zeroStrip_sound north z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -104 ∧ 96 < f.west + f.width ∧
    f.south ≤ -92 ∧ 112 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    201 ≤ f.width ∧ 205 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 208 ≤ f.width ∧ 208 ≤ f.height
  omega

/-- The first and last south crossings both require another row of tiles. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 2 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-88,-72,176,176,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 208 ≤ p.target.width ∧ 224 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- Eight horizontal and four vertical origins. Within the aligned frame
the horizontal origin is fixed, but all four vertical placements fit. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 208) (hh : f.height = 208) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -111 ≤ f.west ∧ f.west ≤ -104 ∧ -95 ≤ f.south ∧ f.south ≤ -92) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -104 ∧ -95 ≤ f.south ∧ f.south ≤ -92) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-104,-104,208,224,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

set_option maxHeartbeats 128000000 in
/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 29966 ∧
      ∀ z, z ∈ cells ↔ finish.symbols z ≠ 0 := by
  rw [tight_endpoint]
  refine ⟨SnapshotCells.enumerate tight reduced,SnapshotCells.distinct _ _,?_,
    SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length]
  decide +kernel

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at2207818 = none ∧
    MovingReplay.run grid1 (ant band) 1 after2207818 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at2515517 = none ∧
    MovingReplay.run grid2 (ant band) 1 after2515517 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at2686879 = none ∧
    MovingReplay.run grid3 (ant band) 1 after2686879 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at3438112 = none ∧
    MovingReplay.run grid4 (ant band) 1 after3438112 ≠ none ∧
    MovingReplay.run grid4 (ant band) 1 at3492374 = none ∧
    MovingReplay.run grid (ant band) 1 after3492374 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at2207818 at2207818 = false ∧
    pad1.check at2515517 at2515517 = false ∧
    pad2.check at2686879 at2686879 = false ∧
    pad3.check at3438112 at3438112 = true ∧
    pad4.check at3492374 at3492374 = false ∧
    pad4.check at3492374 {after3492374 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid4 (ant band) at3492352 21 at3492374 = false ∧
    MovingReplay.check grid4 (ant band) at3492374 490 at3492864 = false ∧
    MovingReplay.check grid (ant band) after3492374 489 at3492864 = false := by decide +kernel

theorem reject_final :
    let stale := {at4194304 with board := at4194304.board.write 35 (at4193792.board.lookup 35)}
    let missing := {at4194304 with board := at4194304.board.write 5 0}
    MovingReplay.check grid (ant band) at4193792 512 stale = false ∧
    MovingReplay.check grid (ant band) at4193792 512 missing = false ∧
    MovingReplay.check grid (ant band) at4193792 512 {at4194304 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at4193792 512 {at4194304 with cell := (68,-47)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at4194304 tight {reduced with heading := .north} = false ∧
    Octa.Repack.check grid at4194304 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at4194304 {tight with south := -93} reduced = false :=
  by decide +kernel

theorem final_pose : at4194304.cell = (68,-48) ∧ at4194304.heading = .south :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega4
