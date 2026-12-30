import GapTypes.Table

/-! Derive the exterior hypothesis of the diagonal solver from a verified
blank replay. It suffices to inspect the relevant corner of the stored
snapshot. The proof also checks the blank complement of the frame. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay
set_option autoImplicit false

def inspect (a : Diagonal) (f : Frame) (s : Snapshot) (B P : Panel) (M : List Cell) :=
  (M.all fun z => decide (a.idle z ∧ f.read s.board z ≠ 0)) &&
  (P.cells.all fun z => decide (¬ a.Q z ∨ f.read s.board z = 0) ||
    if a.idle z then M.any fun y => decide (a.X y ≤ a.X z ∧ a.Y z ≤ a.Y y)
    else decide (B.Inside z))

theorem from_replay {a : Diagonal} {f : Frame} {s : Snapshot} {B P : Panel}
    {M : List Cell} {b : Zone} {T : Nat}
    (seg : f.Segment (ant b) initial s T)
    (covers : ∀ z, a.Q z → f.Inside z → P.Inside z)
    (ok : a.inspect f s B P M = true) : a.Exterior b.word T B M := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have check (z : Cell) (here : a.Q z) (nz : (orbit b.word T).symbols z ≠ 0) :
      (if a.idle z then M.any fun y => decide (a.X y ≤ a.X z ∧ a.Y z ≤ a.Y y)
       else decide (B.Inside z)) = true := by
    rw [(Comparison.state_at seg).2.2] at nz
    have inside : f.Inside z := Classical.byContradiction fun miss => nz (ite_eq_right miss)
    exact (ok.2 _ (P.covers (covers _ here inside))).resolve_left
      (fun h => h.elim (fun no => no here) nz)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    rw [(Comparison.state_at seg).2.2]
    exact ok.1 z hz
  · intro z h idle nz
    simpa only [idle,ite_true,List.any_eq_true,decide_eq_true_eq] using check z h nz
  intro z h active off
  apply Classical.byContradiction
  intro nz
  have inside : B.Inside z := by
    simpa only [active,ite_false,decide_eq_true_eq] using check z h nz
  exact off ⟨z,0,inside,by simp⟩

end AtlasFrontier.LastFailure.Diagonal
