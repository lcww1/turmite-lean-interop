import Quad.LLRRRRLRRLRLRLRR

/-! The longest legal replay in the previous frame, endpoint constraints
in the new frame and checks on both sides of the split interval. -/
namespace AtlasFrontier.Quad
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Quad.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Position at time n is the landing after n moves. Only positions at
strictly smaller times have already been written. -/
theorem exact_horizon (n : Nat) :
    (∀ t, t < n → oldGrid.Inside (pos (ant band) blank t)) ↔ n ≤ 191616 := by
  constructor
  · intro covers
    exact Nat.le_of_not_gt (fun h => first_exit.2.2 (covers 191616 h))
  · intro le t lt
    exact first_exit.1 t (by omega)

theorem no_longer_prefix {a : Snapshot} {n : Nat} (h : 191616 < n) :
    ¬ Segment oldGrid (ant band) initial a n :=
  fun seg => Nat.not_le_of_lt h ((exact_horizon n).mp seg.from_blank.2)

/-- These four sites have nonzero phases at the endpoint. -/
theorem extremes :
    let s := walk (ant band) blank 262144
    s.symbols (-39,2) = 1 ∧ s.symbols (35,4) = 2 ∧
    s.symbols (-19,-33) = 2 ∧ s.symbols (-18,48) = 1 := by
  rw [endpoint]
  decide +kernel

/-- Any frame representing this entire endpoint must contain all four
sites. A phase of zero alone cannot witness an earlier visit. -/
theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 262144 = decode f a) :
    f.west ≤ -39 ∧ 35 < f.west + f.width ∧ f.south ≤ -33 ∧ 48 < f.south + f.height := by
  have inside (z : Cell) (nonzero : (walk (ant band) blank 262144).symbols z ≠ 0) :
      f.Inside z := by
    rw [eq] at nonzero
    by_cases h : f.Inside z
    · exact h
    · exact False.elim (nonzero (by simp [SparseReplay.decode,SparseReplay.read,h]))
  obtain ⟨west,east,south,north⟩ := extremes
  exact ⟨(inside (-39,2) (by rw [west]; decide)).1,
         (inside (35,4) (by rw [east]; decide)).2.1,
         (inside (-19,-33) (by rw [south]; decide)).2.2.1,
         (inside (-18,48) (by rw [north]; decide)).2.2.2⟩

theorem minimum_size {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 262144 = decode f a) :
    75 ≤ f.width ∧ 82 ≤ f.height := by
  have bounds := required_bounds eq
  omega

/-- The chosen rectangle simultaneously minimises both dimensions among
all complete-tile frames that can encode this endpoint, even if translated. -/
theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 262144 = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    grid.width ≤ f.width ∧ grid.height ≤ f.height := by
  have bounds := minimum_size eq
  change 80 ≤ f.width ∧ 96 ≤ f.height
  omega

/-- The added northern tile row is necessary for any whole-tile
extension of the original frame. -/
theorem required_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = Double.LLRRRRLRRLRLRLRR.grid)
    (eq : walk (ant band) blank 262144 = decode p.target a) :
    1 ≤ p.above := by
  have bounds := required_bounds eq
  change p.source = (⟨-40,-40,80,80,4⟩ : Replay.Frame) at old
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Continue.Padding.target,Continue.Padding.height] at bounds
  omega

namespace Tests

/-- Leaving the rectangle is legal on the landing. The very next
departure requires the new margin, even for a single move. -/
theorem crossing :
    at191616.cell = (-10,40) ∧ at191616.heading = .north ∧
    MovingReplay.run oldGrid (ant band) 1 at191616 = none ∧
    MovingReplay.run grid (ant band) 1 at191616 ≠ none ∧
    at191616.board.lookup 26 = 0 ∧ at191744.board.lookup 26 ≠ 0 :=
  by decide +kernel

theorem reject_transfer :
    let missing := {at191616 with board := at191616.board.write 21 0}
    let extra := {at191616 with board := at191616.board.write 26 1}
    pad.check at191616 missing = false ∧ pad.check at191616 extra = false ∧
    pad.check at191616 {at191616 with heading := .south} = false ∧
    pad.check at191616 {at191616 with cell := (-10,39)} = false := by decide +kernel

theorem reject_split :
    let stale := {at191744 with board := at191744.board.write 26 0}
    MovingReplay.check oldGrid (ant band) at191488 127 at191616 = false ∧
    MovingReplay.check oldGrid (ant band) at191616 128 at191744 = false ∧
    MovingReplay.check grid (ant band) at191616 128 stale = false := by decide +kernel

theorem reject_final :
    let stale := {at262144 with board := at262144.board.write 12 (at261888.board.lookup 12)}
    let missing := {at262144 with board := at262144.board.write 26 0}
    MovingReplay.check grid (ant band) at261888 256 stale = false ∧
    MovingReplay.check grid (ant band) at261888 256 missing = false ∧
    MovingReplay.check grid (ant band) at261888 256 {at262144 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at261888 256 {at262144 with cell := (-13,0)} = false :=
  by decide +kernel

theorem final_pose : at262144.cell = (-14,0) ∧ at262144.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Quad
