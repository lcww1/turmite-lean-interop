import Mega32.LLRRRRLRRLRLRLRR
import Mega32.Compact
import Mega24
import Balance.Encode
import Repack

/-! Four sharp frame horizons. The replay frame is already minimal in whole
tiles. Exactly 240 origins work if the tile lattice can shift, but only one
keeps the minimum frame inside the replay frame. -/
namespace AtlasFrontier.Mega32
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega32.LLRRRRLRRLRLRLRR
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 28330788) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 30112457) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 30600150) ∧
    (Octa.Fits (ant band) grid3 n ↔ n ≤ 31363303) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n,
   Octa.horizon prior3 first_exit3.2.2 n⟩

/-- With the current lattice a repack is the identity. -/
theorem LLRRRRLRRLRLRLRR.repacked :
    Octa.Repack.check grid at33554432 tight reduced = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro j _
  apply List.all_eq_true.mpr
  intro i _
  exact decide_eq_true rfl

abbrev finish := walk (ant band) blank 33554432

theorem tight_endpoint : finish = decode tight reduced :=
  endpoint.trans same_state

theorem pose : finish.cell = (-84,-132) ∧ finish.heading = .south := by
  rw [tight_endpoint]
  decide +kernel

/-- The support omits six columns on the west, nine on the east,
six rows on the south, and eight on the north. -/
theorem empty_margins :
    zeroStrip finish (-216) (-200) 6 400 ∧ zeroStrip finish 191 (-200) 9 400 ∧
    zeroStrip finish (-210) (-200) 401 6 ∧ zeroStrip finish (-210) 192 401 8 := by
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-210,-67) = 2 ∧ finish.symbols (190,-55) = 1 ∧
    finish.symbols (-12,-194) = 1 ∧ finish.symbols (-23,191) = 1 := by
  rw [tight_endpoint]
  decide +kernel

/-- A frame contains the support exactly when its edges satisfy these bounds.
Sites previously visited and since restored to zero are irrelevant here. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -210 ∧ 190 < f.west + f.width ∧
    f.south ≤ -194 ∧ 191 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-210,-67) (by rw [west]; decide)).1,
           (h (190,-55) (by rw [east]; decide)).2.1,
           (h (-12,-194) (by rw [south]; decide)).2.2.1,
           (h (-23,191) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-216,-200,416,400,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    obtain ⟨left,right,below,above⟩ := empty_margins
    have west := mt (zeroStrip_sound left z) nz
    have south := mt (zeroStrip_sound below z) nz
    have east := mt (zeroStrip_sound right z) nz
    have north := mt (zeroStrip_sound above z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -210 ∧ 190 < f.west + f.width ∧
    f.south ≤ -194 ∧ 191 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    401 ≤ f.width ∧ 386 ≤ f.height := by
  have bounds := required_bounds eq
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 416 ≤ f.width ∧ 400 ≤ f.height
  omega

/-- Every added tile strip is necessary if the tile lattice stays fixed. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 1 ≤ p.below ∧ 1 ≤ p.above ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-200,-184,384,368,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ _ ∧ 416 ≤ p.target.width ∧ 400 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

/-- On the inherited lattice the origin of a minimum tiled frame is unique. -/
theorem minimum_aligned {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (west : (f.west + 200) % 16 = 0) (south : (f.south + 184) % 16 = 0)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height ∧
    (f.width = grid.width → f.height = grid.height → f.west = -216 ∧ f.south = -200) := by
  have bounds := required_bounds eq
  change 416 ≤ f.width ∧ 400 ≤ f.height ∧ (f.width = 416 → f.height = 400 → _)
  omega

/-- Sixteen possible horizontal origins and fifteen vertical origins.
Only the current frame also lies inside the replay frame. -/
theorem compact_origins (f : Replay.Frame) (hw : f.width = 416) (hh : f.height = 400) :
    ((∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      -225 ≤ f.west ∧ f.west ≤ -210 ∧ -208 ≤ f.south ∧ f.south ≤ -194) ∧
    ((Octa.Repack.contains grid f ∧ ∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
      f.west = -216 ∧ f.south = -200) := by
  rw [Mega2.origin_range exact_support f]
  change _ ∧ ((Octa.Repack.contains ⟨-216,-200,416,400,4⟩ f ∧ _) ↔ _)
  simp only [Octa.Repack.contains]
  omega

theorem witness : finish.symbols (0,0) = 14 := by
  rw [tight_endpoint]
  decide +kernel

/-- Complete criterion for a sparse snapshot, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -210 ∧ 190 < f.west + f.width ∧
     f.south ≤ -194 ∧ 191 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [Balance.encodable_iff,Balance.Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (Balance.fits_decode tight reduced).2
  exact and_congr_right fun _ => Balance.bit_width f finish lower upper

/-- Enumerate all placements in a rectangle of origins, starting in the southwest. -/
def placements (x y : Int) (w h : Nat) : List (Int × Int) :=
  (List.range w).flatMap fun (i : Nat) => (List.range h).map fun (j : Nat) => (x+i,y+j)

theorem placements_mem (x y : Int) (w h : Nat) (a b : Int) :
    (a,b) ∈ placements x y w h ↔
    x ≤ a ∧ a < x+w ∧ y ≤ b ∧ b < y+h := by
  simp only [placements,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,hj,rfl,rfl⟩
    omega
  · intro bounds
    exact ⟨(a-x).toNat,by omega,(b-y).toNat,by omega,by omega,by omega⟩

theorem placements_nodup (x y : Int) (w h : Nat) : (placements x y w h).Nodup := by
  rw [placements,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro j k lt eq
    have := congrArg Prod.snd eq
    simp only at this
    omega
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i j lt a ha b hb eq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
    have := congrArg Prod.fst eq
    simp only at this
    omega

theorem placements_length (x y : Int) (w h : Nat) : (placements x y w h).length = w*h := by
  simp [placements,List.length_flatMap,List.map_const',List.sum_replicate_nat]

def origins := placements (-225) (-208) 16 15

/-- All placements of a minimum tiled frame that can encode the endpoint. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 240 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ a, finish = decode ⟨z.1,z.2,416,400,4⟩ a := by
  refine ⟨placements_nodup _ _ _ _,placements_length _ _ _ _,?_⟩
  rintro ⟨x,y⟩
  rw [possible,origins,placements_mem]
  simp only
  omega

def box : Replay.Frame := ⟨-210,-194,401,386,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      154786 ≤ f.width*f.height ∧
      (f.width*f.height = 154786 ↔
       f.west = -210 ∧ f.south = -194 ∧ f.width = 401 ∧ f.height = 386) := by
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
theorem strip0 : Repack.countRows tight reduced 0 16 = 667 := by decide +kernel
theorem strip1 : Repack.countRows tight reduced 16 16 = 3448 := by decide +kernel
theorem strip2 : Repack.countRows tight reduced 32 16 = 4367 := by decide +kernel
theorem strip3 : Repack.countRows tight reduced 48 16 = 4657 := by decide +kernel
theorem strip4 : Repack.countRows tight reduced 64 16 = 4733 := by decide +kernel
theorem strip5 : Repack.countRows tight reduced 80 16 = 5046 := by decide +kernel
theorem strip6 : Repack.countRows tight reduced 96 16 = 5271 := by decide +kernel
theorem strip7 : Repack.countRows tight reduced 112 16 = 5691 := by decide +kernel
theorem strip8 : Repack.countRows tight reduced 128 16 = 5891 := by decide +kernel
theorem strip9 : Repack.countRows tight reduced 144 16 = 5843 := by decide +kernel
theorem strip10 : Repack.countRows tight reduced 160 16 = 5600 := by decide +kernel
theorem strip11 : Repack.countRows tight reduced 176 16 = 5673 := by decide +kernel
theorem strip12 : Repack.countRows tight reduced 192 16 = 5758 := by decide +kernel
theorem strip13 : Repack.countRows tight reduced 208 16 = 5711 := by decide +kernel
theorem strip14 : Repack.countRows tight reduced 224 16 = 5758 := by decide +kernel
theorem strip15 : Repack.countRows tight reduced 240 16 = 5721 := by decide +kernel
theorem strip16 : Repack.countRows tight reduced 256 16 = 5473 := by decide +kernel
theorem strip17 : Repack.countRows tight reduced 272 16 = 5347 := by decide +kernel
theorem strip18 : Repack.countRows tight reduced 288 16 = 5197 := by decide +kernel
theorem strip19 : Repack.countRows tight reduced 304 16 = 5036 := by decide +kernel
theorem strip20 : Repack.countRows tight reduced 320 16 = 4887 := by decide +kernel
theorem strip21 : Repack.countRows tight reduced 336 16 = 4601 := by decide +kernel
theorem strip22 : Repack.countRows tight reduced 352 16 = 4096 := by decide +kernel
theorem strip23 : Repack.countRows tight reduced 368 16 = 3101 := by decide +kernel
theorem strip24 : Repack.countRows tight reduced 384 16 = 592 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows tight reduced 0 tight.height = 118165 := by
  have h := (Repack.joinCount (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip0 (Repack.joinCount strip1 strip2)) (Repack.joinCount strip3 (Repack.joinCount strip4 strip5)))
    (Repack.joinCount (Repack.joinCount strip6 (Repack.joinCount strip7 strip8)) (Repack.joinCount strip9 (Repack.joinCount strip10 strip11)))) (Repack.joinCount
    (Repack.joinCount (Repack.joinCount strip12 (Repack.joinCount strip13 strip14)) (Repack.joinCount strip15 (Repack.joinCount strip16 strip17)))
    (Repack.joinCount (Repack.joinCount strip18 (Repack.joinCount strip19 strip20))
    (Repack.joinCount (Repack.joinCount strip21 strip22) (Repack.joinCount strip23 strip24)))))
  exact h
end

/-- Distinct sites with nonzero phase at the final clock. A visit
that restores phase zero does not contribute to this count. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 118165 ∧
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
    (¬ ∃ a, finish = decode {box with west := -211} a) ∧
    (¬ ∃ a, finish = decode {box with south := -193} a) := by
  simp only [possible]
  decide

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at28330788 = none ∧
    MovingReplay.run grid1 (ant band) 1 after28330788 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at30112457 = none ∧
    MovingReplay.run grid2 (ant band) 1 after30112457 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at30600150 = none ∧
    MovingReplay.run grid3 (ant band) 1 after30600150 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at31363303 = none ∧
    MovingReplay.run grid (ant band) 1 after31363303 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at28330788 at28330788 = true ∧
    pad1.check at30112457 at30112457 = false ∧
    pad2.check at30600150 at30600150 = false ∧
    pad3.check at31363303 at31363303 = false ∧
    pad3.check at31363303 {after31363303 with heading := .west} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid3 (ant band) at31363072 230 at31363303 = false ∧
    MovingReplay.check grid3 (ant band) at31363303 281 at31363584 = false ∧
    MovingReplay.check grid (ant band) after31363303 280 at31363584 = false := by decide +kernel

theorem reject_final :
    let stale := {at33554432 with board := at33554432.board.write 112 (at33553920.board.lookup 112)}
    let missing := {at33554432 with board := at33554432.board.write 10 0}
    MovingReplay.check grid (ant band) at33553920 512 stale = false ∧
    MovingReplay.check grid (ant band) at33553920 512 missing = false ∧
    MovingReplay.check grid (ant band) at33553920 512 {at33554432 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at33553920 512 {at33554432 with cell := (-84,-131)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at33554432 tight {reduced with heading := .north} = false ∧
    Octa.Repack.check grid at33554432 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at33554432 {tight with west := -217} reduced = false ∧
    Octa.Repack.check grid at33554432 {tight with south := -201} reduced = false :=
  by decide +kernel

theorem final_pose : at33554432.cell = (-84,-132) ∧ at33554432.heading = .south :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega32
