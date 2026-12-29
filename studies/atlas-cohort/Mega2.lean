import Mega2.LLRRRRLRRLRLRLRR
import Mega2.Compact
import Mega

/-! Four further sharp frame horizons. The final snapshot determines
the complete range of origins for minimum-size whole-tile rectangles. -/
namespace AtlasFrontier.Mega2
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega2.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 1237136) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 1696591) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 1866961) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 2062568) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n, Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n, Octa.horizon prior3 first_exit3.2.2 n⟩

abbrev finish := walk (ant band) blank 2097152

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

/-- The compact encoding has three empty columns on the east and
thirteen empty rows on the north, with the upper-right corner counted once. -/
theorem empty_margins :
    zeroStrip finish 81 (-72) 3 176 ∧ zeroStrip finish (-76) 91 157 13 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-76,-11) = 2 ∧ finish.symbols (80,19) = 1 ∧
    finish.symbols (-14,-72) = 1 ∧ finish.symbols (-2,90) = 2 := by
  rw [tight_endpoint]
  decide +kernel

/-- The support at this instant is distinct from the history of writes. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -76 ∧ 80 < f.west + f.width ∧
    f.south ≤ -72 ∧ 90 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-76,-11) (by rw [west]; decide)).1,
           (h (80,19) (by rw [east]; decide)).2.1,
           (h (-14,-72) (by rw [south]; decide)).2.2.1,
           (h (-2,90) (by rw [north]; decide)).2.2.2⟩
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
    f.west ≤ -76 ∧ 80 < f.west + f.width ∧
    f.south ≤ -72 ∧ 90 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    157 ≤ f.width ∧ 163 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 160 ≤ f.width ∧ 176 ≤ f.height
  omega

/-- The first and last north crossings both require another row of tiles. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 2 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-72,-72,144,144,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ 176 ≤ p.target.width ∧ 176 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- Range of placements for an arbitrary support with certified extrema.
Containment describes geometry alone, before any particular tape encoding. -/
theorem origin_range {s : State} {x₀ x₁ y₀ y₁ : Int}
    (h : ∀ f : Replay.Frame, (∀ z, s.symbols z ≠ 0 → f.Inside z) ↔
       f.west ≤ x₀ ∧ x₁ < f.west + f.width ∧
       f.south ≤ y₀ ∧ y₁ < f.south + f.height)
    (f : Replay.Frame) :
    (∀ z, s.symbols z ≠ 0 → f.Inside z) ↔
    x₁ + 1 - f.width ≤ f.west ∧ f.west ≤ x₀ ∧
    y₁ + 1 - f.height ≤ f.south ∧ f.south ≤ y₀ := by
  rw [h]
  omega

/-- Four possible horizontal origins and fourteen vertical origins.
Requiring containment in the specific replay frame fixes the vertical origin. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 160) (hh : f.height = 176) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -79 ≤ f.west ∧ f.west ≤ -76 ∧ -85 ≤ f.south ∧ f.south ≤ -72) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -79 ≤ f.west ∧ f.west ≤ -76 ∧ f.south = -72) := by
  rw [origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-88,-72,176,176,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at1237136 = none ∧
    MovingReplay.run grid1 (ant band) 1 after1237136 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at1696591 = none ∧
    MovingReplay.run grid2 (ant band) 1 after1696591 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at1866961 = none ∧
    MovingReplay.run grid3 (ant band) 1 after1866961 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at2062568 = none ∧
    MovingReplay.run grid (ant band) 1 after2062568 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at1237136 at1237136 = true ∧
    pad1.check at1696591 at1696591 = false ∧
    pad2.check at1866961 at1866961 = false ∧
    pad3.check at2062568 at2062568 = true ∧
    pad3.check at2062568 {after2062568 with heading := .east} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid1 (ant band) at1696256 334 at1696591 = false ∧
    MovingReplay.check grid1 (ant band) at1696591 177 at1696768 = false ∧
    MovingReplay.check grid2 (ant band) after1696591 176 at1696768 = false := by decide +kernel

theorem reject_final :
    let stale := {at2097152 with board := at2097152.board.write 60 (at2096640.board.lookup 60)}
    let missing := {at2097152 with board := at2097152.board.write 5 0}
    MovingReplay.check grid (ant band) at2096640 512 stale = false ∧
    MovingReplay.check grid (ant band) at2096640 512 missing = false ∧
    MovingReplay.check grid (ant band) at2096640 512 {at2097152 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at2096640 512 {at2097152 with cell := (-2,19)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at2097152 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at2097152 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at2097152 {tight with south := -73} reduced = false :=
  by decide +kernel

theorem final_pose : at2097152.cell = (-2,20) ∧ at2097152.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega2
