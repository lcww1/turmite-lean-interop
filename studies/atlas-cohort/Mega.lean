import Mega.LLRRRRLRRLRLRLRR
import Mega.Compact
import Octa

/-! A million moves from blank. The exact endpoint support bounds need
only three narrow strips of the smaller encoding and four nonzero cells. -/
namespace AtlasFrontier.Mega
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Mega.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 778501) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 806463) ∧
    (Octa.Fits (ant band) grid2 n ↔ n ≤ 1046450) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n, Octa.horizon prior1 first_exit1.2.2 n,
   Octa.horizon prior2 first_exit2.2.2 n⟩

theorem tight_endpoint : walk (ant band) blank 1048576 = decode tight reduced :=
  endpoint.trans same_state

/-- A finite zero test for a rectangular strip, with any signed origin. -/
def zeroStrip (s : State) (x y : Int) (w h : Nat) : Bool :=
  (List.range h).all fun j =>
    (List.range w).all fun i => decide (s.symbols (x+i,y+j) = 0)

theorem zeroStrip_sound {s : State} {x y : Int} {w h : Nat}
    (ok : zeroStrip s x y w h = true) (z : Cell)
    (inside : x ≤ z.1 ∧ z.1 < x+w ∧ y ≤ z.2 ∧ z.2 < y+h) :
    s.symbols z = 0 := by
  let i := (z.1-x).toNat
  let j := (z.2-y).toNat
  have row := List.all_eq_true.mp ok j (List.mem_range.mpr (by unfold j; omega))
  have cell := of_decide_eq_true (List.all_eq_true.mp row i
    (List.mem_range.mpr (by unfold i; omega)))
  have eq : (x+i,y+j) = z := by
    unfold i j
    ext <;> simp <;> omega
  rwa [eq] at cell

abbrev finish := walk (ant band) blank 1048576

/-- The 128 × 144 frame has five unused columns on the east, fourteen
unused rows on the south and one unused row on the north. -/
theorem empty_margins :
    zeroStrip finish 61 (-72) 5 144 ∧ zeroStrip finish (-62) (-72) 123 14 ∧
    zeroStrip finish (-62) 71 123 1 := by
  unfold finish
  rw [tight_endpoint]
  decide +kernel

theorem extremes :
    finish.symbols (-62,23) = 1 ∧ finish.symbols (60,15) = 1 ∧
    finish.symbols (-2,-58) = 1 ∧ finish.symbols (18,70) = 1 := by
  unfold finish
  rw [endpoint]
  decide +kernel

/-- This is the bounding box of the nonzero *endpoint*, independently
of the locations of earlier writes to cells which have since reset. -/
theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -62 ∧ 60 < f.west + f.width ∧
    f.south ≤ -58 ∧ 70 < f.south + f.height := by
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := extremes
    exact ⟨(h (-62,23) (by rw [west]; decide)).1,
           (h (60,15) (by rw [east]; decide)).2.1,
           (h (-2,-58) (by rw [south]; decide)).2.2.1,
           (h (18,70) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : tight.Inside z := by
      unfold finish at nz
      rw [tight_endpoint] at nz
      by_cases h : tight.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    simp only [tight,Replay.Frame.Inside] at inside
    obtain ⟨east,south,north⟩ := empty_margins
    have e := mt (zeroStrip_sound east z) nz
    have s := mt (zeroStrip_sound south z) nz
    have n := mt (zeroStrip_sound north z) nz
    unfold Replay.Frame.Inside
    omega

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : finish = decode f a) :
    f.west ≤ -62 ∧ 60 < f.west + f.width ∧
    f.south ≤ -58 ∧ 70 < f.south + f.height := by
  apply (exact_support f).mp
  intro z nz
  rw [eq] at nz
  by_cases h : f.Inside z
  · exact h
  · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))

theorem minimum_size {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a) :
    123 ≤ f.width ∧ 129 ≤ f.height := by
  have bounds := required_bounds eq
  omega

/-- Least dimensions among all whole-tile encodings, allowing a new origin. -/
theorem minimum_tiled {f : Replay.Frame} {a : Snapshot} (eq : finish = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 128 ≤ f.width ∧ 144 ≤ f.height
  omega

/-- With the 524,288-move origin and whole-tile padding, the west, east
and south margins must all grow. The north margin can stay unchanged. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : finish = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 1 ≤ p.below ∧
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have bounds := required_bounds eq
  change p.source = (⟨-56,-56,112,128,4⟩ : Replay.Frame) at old
  change _ ∧ _ ∧ _ ∧ 144 ≤ p.target.width ∧ 144 ≤ p.target.height
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds ⊢
  omega

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at778501 = none ∧
    MovingReplay.run grid1 (ant band) 1 after778501 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at806463 = none ∧
    MovingReplay.run grid2 (ant band) 1 after806463 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at1046450 = none ∧
    MovingReplay.run grid (ant band) 1 after1046450 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at778501 at778501 = false ∧
    pad1.check at806463 at806463 = false ∧
    pad2.check at1046450 at1046450 = false ∧
    pad2.check at1046450 {after1046450 with heading := .north} = false :=
  by decide +kernel

theorem reject_split :
    MovingReplay.check grid1 (ant band) at806400 62 at806463 = false ∧
    MovingReplay.check grid1 (ant band) at806463 449 at806912 = false ∧
    MovingReplay.check grid2 (ant band) after806463 448 at806912 = false := by decide +kernel

theorem reject_final :
    let stale := {at1048576 with board := at1048576.board.write 14 (at1048064.board.lookup 14)}
    let missing := {at1048576 with board := at1048576.board.write 5 0}
    MovingReplay.check grid (ant band) at1048064 512 stale = false ∧
    MovingReplay.check grid (ant band) at1048064 512 missing = false ∧
    MovingReplay.check grid (ant band) at1048064 512 {at1048576 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at1048064 512 {at1048576 with cell := (22,-37)} = false :=
  by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at1048576 tight {reduced with heading := .south} = false ∧
    Octa.Repack.check grid at1048576 tight {reduced with board := .empty} = false ∧
    Octa.Repack.check grid at1048576 {tight with south := -73} reduced = false :=
  by decide +kernel

theorem final_pose : at1048576.cell = (22,-38) ∧ at1048576.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Mega
