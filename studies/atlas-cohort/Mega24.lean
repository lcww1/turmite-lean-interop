import Mega24.LLRRRRLRRLRLRLRR
import Mega24.Compact
import Mega16
import Balance.Encode
import Repack

/-! Six sharp frame horizons. The final aligned frame needs 24 × 23 tiles.
Retiling the endpoint on both axes allows 23 × 22 tiles at 18 different
origins. Partial tiles allow a unique smallest logical rectangle. -/
namespace AtlasFrontier.Mega24
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega24.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 17084446) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 18930233) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 19879167) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 20611688) ∧
    (Octa.Fits (ant band) grid4 n ↔ n ≤ 23236170) ∧
    (Octa.Fits (ant band) grid5 n ↔ n ≤ 24534847) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n,
   Octa.horizon prior3 first_exit3.2.2 n,
   Octa.horizon prior4 first_exit4.2.2 n,
   Octa.horizon prior5 first_exit5.2.2 n⟩

abbrev finish := walk (ant band) blank 25165824

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (-16,-24) ∧ finish.heading = .north := by
  rw [tight_endpoint]
  decide +kernel

/-- The compact encoding has five empty columns at the east and two empty rows at the north. -/
theorem empty_margins :
    zeroStrip finish 170 (-170) 5 352 ∧ zeroStrip finish (-193) 180 363 2 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-193,14) = 1 ∧ finish.symbols (169,102) = 2 ∧
    finish.symbols (-16,-170) = 1 ∧ finish.symbols (-37,179) = 2 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -193 ∧ 169 < f.west + f.width ∧
    f.south ≤ -170 ∧ 179 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-193,14) (by rw [west]; decide)).1,
           (h (169,102) (by rw [east]; decide)).2.1,
           (h (-16,-170) (by rw [south]; decide)).2.2.1,
           (h (-37,179) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    simp only [tight,Replay.Frame.Inside] at inside
    obtain ⟨right,above⟩ := empty_margins
    have east := mt (zeroStrip_sound right z) nz
    have north := mt (zeroStrip_sound above z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -193 ∧ 169 < f.west + f.width ∧
    f.south ≤ -170 ∧ 179 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    363 ≤ f.width ∧ 350 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 368 ≤ f.width ∧ 352 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 2 ≤ p.right ∧ 2 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-184,-152,336,320,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 384 ≤ p.target.width ∧ 368 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- Even dropping the requirement to contain the initial frame cannot shrink
either dimension if both edges in each direction stay on the inherited grid. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 184) % 16 = 0) (south : (f.south + 152) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height := by
  have bounds := required_bounds eq
  change 384 ≤ f.width ∧ 368 ≤ f.height
  omega

/-- Six horizontal origins and three vertical origins. Every combination
lies inside the final replay frame. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 368) (hh : f.height = 352) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -198 ≤ f.west ∧ f.west ≤ -193 ∧ -172 ≤ f.south ∧ f.south ≤ -170) ∧
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) → Octa.Repack.contains grid f) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ (_ → Octa.Repack.contains ⟨-200,-184,384,368,4⟩ f)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (0,0) = 14 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -193 ∧ 169 < f.west + f.width ∧
     f.south ≤ -170 ∧ 179 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

private def westOrigins : List Int := [-198,-197,-196,-195,-194,-193]
private def southOrigins : List Int := [-172,-171,-170]
def origins : List Cell :=
  westOrigins.flatMap fun x => southOrigins.map fun y => (x,y)

/-- All eighteen placements of a minimum tiled frame actually encode the state. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 18 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,368,352,4⟩ a := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp [origins]
  simp [westOrigins,southOrigins]
  omega

def box : Replay.Frame := ⟨-193,-170,363,350,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      127050 ≤ f.width*f.height ∧
      (f.width*f.height = 127050 ↔
       f.west = -193 ∧ f.south = -170 ∧ f.width = 363 ∧ f.height = 350) := by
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

/- Separate kernel checks for disjoint strips. The balanced join uses the
indices in the theorem statements without unfolding the cell counts. -/
theorem strip0 : Repack.countRows tight reduced 0 16 = 1592 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 3768 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 4155 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 4364 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 4685 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 4954 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 5069 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 5008 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 4930 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 5060 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 5191 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 5189 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 5210 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 5103 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 4867 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 4737 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 4688 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 4697 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 4309 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 4059 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 3436 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 1064 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 96135 := by
  have h := (Repack.joinCount (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip0 strip1) (Repack.joinCount strip2 (Repack.joinCount strip3 strip4)))
    (Repack.joinCount (Repack.joinCount strip5 (Repack.joinCount strip6 strip7)) (Repack.joinCount strip8 (Repack.joinCount strip9 strip10)))) (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip11 strip12) (Repack.joinCount strip13 (Repack.joinCount strip14 strip15)))
    (Repack.joinCount (Repack.joinCount strip16 (Repack.joinCount strip17 strip18)) (Repack.joinCount strip19 (Repack.joinCount strip20 strip21)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 96135 ∧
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

/-- Reducing the bit width or moving a tight logical edge loses information. -/
theorem reject_encodings :
    (¬ ∃ a, finish = decode {box with bits := 3} a) ∧
    (¬ ∃ a, finish = decode {box with west := -194} a) ∧
    (¬ ∃ a, finish = decode {box with south := -169} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at17084446 = none ∧
    MovingReplay.run grid1 (ant band) 1 after17084446 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at18930233 = none ∧
    MovingReplay.run grid2 (ant band) 1 after18930233 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at19879167 = none ∧
    MovingReplay.run grid3 (ant band) 1 after19879167 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at20611688 = none ∧
    MovingReplay.run grid4 (ant band) 1 after20611688 ≠ none ∧
    MovingReplay.run grid4 (ant band) 1 at23236170 = none ∧
    MovingReplay.run grid5 (ant band) 1 after23236170 ≠ none ∧
    MovingReplay.run grid5 (ant band) 1 at24534847 = none ∧
    MovingReplay.run grid (ant band) 1 after24534847 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at17084446 at17084446 = false ∧
    pad1.check at18930233 at18930233 = false ∧
    pad2.check at19879167 at19879167 = false ∧
    pad3.check at20611688 at20611688 = true ∧
    pad4.check at23236170 at23236170 = false ∧
    pad5.check at24534847 at24534847 = false ∧
    pad5.check at24534847 {after24534847 with heading := .west} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid5 (ant band) at24534528 318 at24534847 = false ∧
    MovingReplay.check grid5 (ant band) at24534847 193 at24535040 = false ∧
    MovingReplay.check grid (ant band) after24534847 192 at24535040 = false := by decide +kernel

theorem reject_final :
    let stale := {at25165824 with board := at25165824.board.write 251 (at25165312.board.lookup 251)}
    let missing := {at25165824 with board := at25165824.board.write 10 0}
    MovingReplay.check grid (ant band) at25165312 512 stale = false ∧
    MovingReplay.check grid (ant band) at25165312 512 missing = false ∧
    MovingReplay.check grid (ant band) at25165312 512 {at25165824 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at25165312 512 {at25165824 with cell := (-16,-23)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at25165824 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at25165824 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at25165824 {tight with west := -194} reduced = false ∧
    Octa.Repack.check grid at25165824 {tight with south := -171} reduced = false :=
  by decide +kernel

theorem final_pose : at25165824.cell = (-16,-24) ∧ at25165824.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega24
