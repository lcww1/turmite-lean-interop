import Double.LLRRRRLRRLRLRLRR

/-! Bounds forced by the decoded endpoint, and checks at the frame
enlargement, a later block boundary and the final state. -/
namespace AtlasFrontier.Double
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Double.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Each of the four bounding lines contains a nonblank cell. -/
theorem extremes :
    let s := walk (ant band) blank 131072
    s.symbols (-30,-13) = 1 ∧ s.symbols (29,8) = 2 ∧
    s.symbols (-2,-28) = 1 ∧ s.symbols (-9,37) = 1 := by
  rw [endpoint]
  decide +kernel

/-- A full snapshot decoding to this endpoint needs at least 60 columns
and 66 rows. A visit whose phase returns to zero need not leave evidence
of this kind. -/
theorem required_bounds {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant band) blank 131072 = decode f a) :
    f.west ≤ -30 ∧ 29 < f.west + f.width ∧ f.south ≤ -28 ∧ 37 < f.south + f.height := by
  have inside (z : Cell) (nonzero : (walk (ant band) blank 131072).symbols z ≠ 0) :
      f.Inside z := by
    rw [eq] at nonzero
    by_cases h : f.Inside z
    · exact h
    · exact False.elim (nonzero (by simp [SparseReplay.decode,SparseReplay.read,h]))
  obtain ⟨west,east,south,north⟩ := extremes
  exact ⟨(inside (-30,-13) (by rw [west]; decide)).1,
         (inside (29,8) (by rw [east]; decide)).2.1,
         (inside (-2,-28) (by rw [south]; decide)).2.2.1,
         (inside (-9,37) (by rw [north]; decide)).2.2.2⟩

/-- Relative to the old rectangle and keeping its tile alignment, at
least one additional column east and one additional row south are needed. -/
theorem required_padding {p : Continue.Padding} {a : Snapshot}
    (prior : p.source = Continue.LLRRRRLRRLRLRLRR.grid)
    (eq : walk (ant band) blank 131072 = decode p.target a) :
    1 ≤ p.right ∧ 1 ≤ p.below := by
  have bounds := required_bounds eq
  change p.source = (⟨-40,-24,64,64,4⟩ : Replay.Frame) at prior
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at prior
  simp only [Continue.Padding.target,Continue.Padding.width,Continue.Padding.height] at bounds
  omega

namespace Tests

/-- Both new margins must be blank at the handover. -/
theorem reject_transfer :
    let old := Continue.LLRRRRLRRLRLRLRR.at65536
    let dropped := {at65536 with board := at65536.board.write 6 0}
    let south := {at65536 with board := at65536.board.write 2 1}
    let east := {at65536 with board := at65536.board.write 14 1}
    pad.check old dropped = false ∧ pad.check old south = false ∧ pad.check old east = false ∧
    pad.check old {at65536 with heading := .north} = false ∧
    pad.check old {at65536 with cell := (0,0)} = false := by decide +kernel

/-- Later both margins contain unchanged values, and a third tile changes. -/
theorem seam :
    at65536.board.lookup 2 = 0 ∧ at65536.board.lookup 14 = 0 ∧
    at90112.board.lookup 2 ≠ 0 ∧ at90112.board.lookup 14 ≠ 0 ∧
    at90112.board.lookup 2 = at90368.board.lookup 2 ∧
    at90112.board.lookup 14 = at90368.board.lookup 14 ∧
    at90112.board.lookup 13 ≠ at90368.board.lookup 13 := by decide +kernel

theorem reject_seam :
    let south := {at90368 with board := at90368.board.write 2 0}
    let east := {at90368 with board := at90368.board.write 14 0}
    let stale := {at90368 with board := at90368.board.write 13 (at90112.board.lookup 13)}
    MovingReplay.check grid (ant band) at90112 256 south = false ∧
    MovingReplay.check grid (ant band) at90112 256 east = false ∧
    MovingReplay.check grid (ant band) at90112 256 stale = false := by decide +kernel

theorem reject_final :
    MovingReplay.check grid (ant band) at130816 256 {at131072 with heading := .south} = false ∧
    MovingReplay.check grid (ant band) at130816 256 {at131072 with cell := (0,23)} = false :=
  by decide +kernel

theorem final_pose : at131072.cell = (0,24) ∧ at131072.heading = .north :=
  by decide +kernel

end Tests
end AtlasFrontier.Double
