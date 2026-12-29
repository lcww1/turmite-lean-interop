import Octa.LLRRRRLRRLRLRLRR
import Octa.Compact

/-! Four exact frame horizons for one blank walk. The final state admits
a smaller whole-tile frame if we allow the tile origin to shift. -/
namespace AtlasFrontier.Octa
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Octa.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def Fits (w : Word) (f : Replay.Frame) (n : Nat) :=
  ∀ t, t < n → f.Inside (pos w blank t)

/-- A segment ends with the landing at n, which need not lie within the
frame. Extending by a single move would require writing the landing cell. -/
theorem horizon {f : Replay.Frame} {w : Word} {m : Nat} {a : Snapshot}
    (seg : Segment f w initial a m) (out : ¬ f.Inside (pos w blank m)) (n : Nat) :
    Fits w f n ↔ n ≤ m := by
  constructor
  · intro covers
    exact Nat.le_of_not_gt (fun h => out (covers m h))
  · intro h t lt
    exact seg.from_blank.2 t (Nat.lt_of_lt_of_le lt h)

theorem exact_horizons (n : Nat) :
    (Fits (ant band) grid0 n ↔ n ≤ 287741) ∧
    (Fits (ant band) grid1 n ↔ n ≤ 355199) ∧
    (Fits (ant band) grid2 n ↔ n ≤ 401040) ∧
    (Fits (ant band) grid3 n ↔ n ≤ 451510) :=
  ⟨horizon prior0 first_exit0.2.2 n,horizon prior1 first_exit1.2.2 n,
   horizon prior2 first_exit2.2.2 n,horizon prior3 first_exit3.2.2 n⟩

/-- Four nonzero phases in the final board constrain every lossless encoding. -/
theorem extremes :
    let s := walk (ant band) blank 524288
    s.symbols (-50,5) = 1 ∧ s.symbols (45,16) = 2 ∧
    s.symbols (-6,-46) = 2 ∧ s.symbols (-18,60) = 1 := by
  rw [endpoint]
  decide +kernel

theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 524288 = decode f a) :
    f.west ≤ -50 ∧ 45 < f.west + f.width ∧ f.south ≤ -46 ∧ 60 < f.south + f.height := by
  have inside (z : Cell) (nonzero : (walk (ant band) blank 524288).symbols z ≠ 0) :
      f.Inside z := by
    rw [eq] at nonzero
    by_cases h : f.Inside z
    · exact h
    · exact False.elim (nonzero (by simp [SparseReplay.decode,SparseReplay.read,h]))
  obtain ⟨west,east,south,north⟩ := extremes
  exact ⟨(inside (-50,5) (by rw [west]; decide)).1,
         (inside (45,16) (by rw [east]; decide)).2.1,
         (inside (-6,-46) (by rw [south]; decide)).2.2.1,
         (inside (-18,60) (by rw [north]; decide)).2.2.2⟩

theorem minimum_size {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 524288 = decode f a) :
    96 ≤ f.width ∧ 107 ≤ f.height := by
  have bounds := required_bounds eq
  omega

/-- Each of the four margins had to grow, provided the original
80 × 96 frame is extended by adding complete tile rows and columns. -/
theorem required_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0)
    (eq : walk (ant band) blank 524288 = decode p.target a) :
    1 ≤ p.left ∧ 1 ≤ p.right ∧ 1 ≤ p.below ∧ 1 ≤ p.above := by
  have bounds := required_bounds eq
  change p.source = (⟨-40,-40,80,96,4⟩ : Replay.Frame) at old
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds
  omega

theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0)
    (eq : walk (ant band) blank 524288 = decode p.target a) :
    grid.width ≤ p.target.width ∧ grid.height ≤ p.target.height := by
  have growth := required_padding old eq
  change 112 ≤ p.target.width ∧ 128 ≤ p.target.height
  change p.source = (⟨-40,-40,80,96,4⟩ : Replay.Frame) at old
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height]
  omega

/-- Changing the alignment allows an exact encoding in just 42 tiles.
This describes the endpoint. The proof above ran in successively padded frames. -/
theorem tight_endpoint : walk (ant band) blank 524288 = decode tight reduced :=
  endpoint.trans same_state

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 524288 = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := minimum_size eq
  change 96 ≤ f.width ∧ 112 ≤ f.height
  omega

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at287741 = none ∧
    MovingReplay.run grid1 (ant band) 1 after287741 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at355199 = none ∧
    MovingReplay.run grid2 (ant band) 1 after355199 ≠ none ∧
    MovingReplay.run grid2 (ant band) 1 at401040 = none ∧
    MovingReplay.run grid3 (ant band) 1 after401040 ≠ none ∧
    MovingReplay.run grid3 (ant band) 1 at451510 = none ∧
    MovingReplay.run grid (ant band) 1 after451510 ≠ none :=
  by decide +kernel

theorem reject_transfers :
    pad0.check at287741 at287741 = false ∧
    pad1.check at355199 at355199 = false ∧
    pad2.check at401040 at401040 = true ∧
    pad2.check at401040 {after401040 with board := after401040.board.write 44 1} = false ∧
    pad3.check at451510 at451510 = false ∧
    pad3.check at451510 {after451510 with heading := .north} = false :=
  by decide +kernel

theorem reject_split :
    let stale := {at287744 with board := at287744.board.write 18 0}
    MovingReplay.check grid0 (ant band) at287488 252 at287741 = false ∧
    MovingReplay.check grid0 (ant band) at287741 3 at287744 = false ∧
    MovingReplay.check grid1 (ant band) after287741 3 stale = false := by decide +kernel

theorem reject_final :
    let stale := {at524288 with board := at524288.board.write 32 (at524032.board.lookup 32)}
    let missing := {at524288 with board := at524288.board.write 1 0}
    MovingReplay.check grid (ant band) at524032 256 stale = false ∧
    MovingReplay.check grid (ant band) at524032 256 missing = false ∧
    MovingReplay.check grid (ant band) at524032 256 {at524288 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at524032 256 {at524288 with cell := (10,17)} = false :=
  by decide +kernel

theorem reject_repack :
    Repack.check grid at524288 tight {reduced with heading := .north} = false ∧
    Repack.check grid at524288 tight {reduced with board := .empty} = false ∧
    Repack.check grid at524288 {tight with south := -57} reduced = false := by decide +kernel

theorem final_pose : at524288.cell = (10,18) ∧ at524288.heading = .south :=
  by decide +kernel

end Tests
end AtlasFrontier.Octa
