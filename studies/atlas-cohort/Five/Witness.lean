import Five.Count
import Five.Corners

/-! The five interruptions have a common stationary witness. The same
physical cell also explains the failures at every larger lag. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Replay
open LastFailure.Diagonal

def mark : Cell := (-72,59)

def east (i : Nat) : Int := if i < 3036 then -70 else if i < 3038 then -71 else -72

theorem edges_at {i : Nat} (lo : 3016 ≤ i) (hi : i < 3048) :
    axis.Edges band.word (905365+i) 610 (-483) (-5*east i) := by
  have step (g : Profile) (mem : g ∈ plan) (l : g.lo ≤ i-2440) (u : i-2440 < g.stop)
      (x : axis.high g.box + 4*axis.u = -483)
      (y : axis.low g.box + 4*axis.u = -5*east i) :
      axis.Edges band.word (905365+i) 610 (-483) (-5*east i) := by
    have e := (edges (a:=axis) solver.phase.positive (solver.hulls g mem _ l u)).later
      (fun t ht => solver.tail.tr t (by omega)) 4
    rw [show 905365+(i-2440)+610*4 = 905365+i by omega] at e
    rw [← x,← y]
    exact e
  by_cases a : i < 3036
  · exact step plan[21] (List.getElem_mem _)
      (by change 576 ≤ _;omega) (by change _ < 596;omega) (by decide)
      (by rw [east,ite_eq_left a];decide)
  by_cases b : i < 3038
  · exact step plan[22] (List.getElem_mem _)
      (by change 596 ≤ _;omega) (by change _ < 598;omega) (by decide)
      (by rw [east,ite_eq_right a,ite_eq_left b];decide)
  · exact step plan[23] (List.getElem_mem _)
      (by change 598 ≤ _;omega) (by change _ < 608;omega) (by decide)
      (by rw [east,ite_eq_right a,ite_eq_right b];decide)

theorem box_edges {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048) (pos : 0 < m) :
    axis.Edges band.word (905365+i) (610*m)
      (-483 + ((m-1:Nat):Int)*35) (-5*east i) :=
  (edges_at lo hi).multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos solver.phase.positive pos

theorem ink : (orbit band.word 905365).symbols mark = 1 := by
  rw [(Comparison.state_at seg905365).2.2]
  decide +kernel

/-- All forward shifts, including shifts smaller than three periods. -/
theorem empty_ray (m : Nat) (pos : 0 < m) :
    (orbit band.word 905365).symbols (shift (scale axis.d m) 1 mark) = 0 := by
  rw [(Comparison.state_at seg905365).2.2]
  by_cases small : m < 8
  · have h : ((List.range 8).all fun n =>
        decide (grid.read at905365.board (shift (scale axis.d n) 1 mark) = 0 ∨ n = 0)) = true := by
      decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp h m (List.mem_range.mpr small))).resolve_right
      (Nat.ne_of_gt pos)
  have out : ¬ grid.Inside (shift (scale axis.d m) 1 mark) := by
    simp [Frame.Inside,grid,shift,scale,mark,axis,Diagonal.d,Diagonal.sx,Diagonal.sy]
    omega
  exact ite_eq_right out

theorem shared {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048) (big : 3 ≤ m) :
    axis.Blocker band.word (905365+i) 610 m 0 mark ∧
    Clash band.word (905365+i) (610*m) (scale axis.d m) 0 mark 1 0 ∧
    ¬ Good band.word (905365+i) (610*m) (scale axis.d m) := by
  have pos : 0 < m := by omega
  have x : axis.X mark ≤ -483 + ((m-1:Nat):Int)*35 := by
    change (-413 : Int) ≤ _
    omega
  have y : -5*east i ≤ axis.Y mark := by
    change _ ≤ (360 : Int)
    unfold east
    split <;> (try split) <;> omega
  exact solver.tail.one_zero (z:=mark) (S:=905365+i) solver.boundary (by omega) (by omega) pos
    (box_edges lo hi pos) (by decide) ink (empty_ray m pos) (by decide) x y

end AtlasFrontier.Five
