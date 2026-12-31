import Gap328.Spectrum
import Gap328.Release

/-! A single extremal mark controls the fifty successes and the whole
interruption. The same two edge calculations apply to every multiplier. -/

namespace AtlasFrontier.Gap328
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def unused : List Cell := [(48,-69),(48,-68),(48,-67),(48,-66)]

/-- All idle ink in the relevant quadrant consists of four ones. -/
theorem checked :
    ((⟨48,-80,32,23⟩ : Panel).cells.filter fun z =>
      decide (axis.idle z ∧ grid.read at508401.board z ≠ 0)) = unused ∧
    (unused.all fun z => decide (grid.read at508401.board z = 1)) = true ∧
    (unused.all fun z => decide (axis.idle z)) = true := by decide +kernel

theorem fixed (S : Nat) (h : 508401 ≤ S) (z : Cell) (mem : z ∈ unused) :
    (orbit band.word S).symbols z = 1 := by
  have idle := of_decide_eq_true (List.all_eq_true.mp checked.2.2 z mem)
  rw [solver.tail.unchanged idle h,(Comparison.state_at seg508401).2.2]
  exact of_decide_eq_true (List.all_eq_true.mp checked.2.1 z mem)

/-- The finite calculation exhausts the infinite quadrant even after the
ant leaves the replay frame. -/
theorem idle_support (S : Nat) (h : 508401 ≤ S) (z : Cell) :
    axis.Q z ∧ axis.idle z ∧ (orbit band.word S).symbols z ≠ 0 ↔ z ∈ unused := by
  constructor
  · rintro ⟨q,idle,ink⟩
    rw [solver.tail.unchanged idle h,(Comparison.state_at seg508401).2.2] at ink
    have mem : grid.Inside z := by
      apply Classical.byContradiction
      intro outside
      exact ink (by simp [TurmiteInterop.Replay.Frame.read,outside])
    have inside : (⟨48,-80,32,23⟩ : Panel).Inside z := by
      change (⟨-64,-80,144,160,4⟩ : TurmiteInterop.Replay.Frame).Inside z at mem
      simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
        Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
        Bool.false_eq_true,ite_false,ite_true,TurmiteInterop.Replay.Frame.Inside,
        Panel.Inside] at q mem ⊢
      omega
    rw [← checked.1,List.mem_filter]
    exact ⟨Panel.covers _ inside,decide_eq_true ⟨idle,ink⟩⟩
  intro mem
  have q : (unused.all fun y => decide (axis.Q y)) = true := by decide
  exact ⟨of_decide_eq_true (List.all_eq_true.mp q z mem),
    of_decide_eq_true (List.all_eq_true.mp checked.2.2 z mem),
    by rw [fixed S h z mem]; decide⟩

def depth (S : Nat) : Int := if S < 508773 then 65 else if S < 508963 then 66 else 67

theorem bounds :
    (plan.all fun g => decide (g.lo < 316 → axis.low g.box = 46 ∧
      (g.stop ≤ 44 ∧ axis.high g.box = 63 ∨
        44 ≤ g.lo ∧ g.stop ≤ 234 ∧ axis.high g.box = 64 ∨
        234 ≤ g.lo ∧ axis.high g.box = 65))) = true := by decide +kernel

theorem profile_later {r : Nat} {g : Profile} (mem : g ∈ plan)
    (lo : g.lo ≤ r) (hi : r < g.stop) :
    axis.Edges band.word (508401+r+328) 328 (axis.high g.box+2) (axis.low g.box+2) := by
  have h := solver.hulls g mem r lo hi
  exact (Diagonal.edges (a:=axis) positive h).later (fun t ht => solver.tail.tr t (by omega)) 1

/-- For every start in either finite interval, the west edge is 48 and
the south edge is minus the displayed depth. -/
theorem edges (S : Nat) (lo : 508723 ≤ S) (hi : S < 509045) :
    axis.Edges band.word S 328 (depth S) 48 := by
  by_cases early : S < 508729
  · let r := S-508401
    have h := solver.hulls plan[8] (List.getElem_mem _) r
      (show 322 ≤ r by unfold r; omega) (show r < 328 by unfold r; omega)
    rw [show depth S = 65 from ite_eq_left (by omega), show S = 508401+r by unfold r; omega]
    exact Diagonal.edges (a:=axis) positive h
  let r := S-508729
  have small : r < 316 := by unfold r; omega
  obtain ⟨g,mem,a,b⟩ := solver.cover r (by omega)
  obtain ⟨west,south⟩ := of_decide_eq_true (List.all_eq_true.mp bounds g mem)
    (show g.lo < 316 by omega)
  have h := profile_later mem a b
  have same : depth S = axis.high g.box+2 := by
    unfold depth
    unfold r at a b
    repeat' first | split | omega
  rw [west,show 508401+r+328 = S by unfold r; omega,← same] at h
  exact h

theorem release : axis.Edges band.word 509045 328 67 49 :=
  profile_later (r := 316) (g := plan[7]) (List.getElem_mem _) (by decide) (by decide)

/-- Once released, the path stays strictly east of all four marks. -/
theorem east_after (S : Nat) (h : 509045 ≤ S) : 49 ≤ (orbit band.word S).cell.1 := by
  have le := solver.tail.later_floor (by decide) release S h
  change 49 ≤ (orbit band.word S).cell.1*1 at le
  omega

theorem released (m S : Nat) (hm : 0 < m) (h : 509045 ≤ S) : Pass m S := by
  exact solver.tail.all_after solver.boundary (by decide) (by decide) release
    (by simp only [marks,List.mem_singleton]; rintro z rfl; decide) h hm

/-- At west edge 48, later translated copies cannot bring the mark
back into the rectangle. Only its inclusion at copy zero matters. -/
theorem reaches (H : Int) (m : Nat) : axis.Reached H 48 m (48,-66) ↔ 66 ≤ H := by
  constructor
  · rintro ⟨j,x,y⟩
    change (66:Int) ≤ H+j*(m*axis.u) at x
    change (48:Int)+j*(m*axis.u) ≤ 48 at y
    omega
  intro h
  refine ⟨0,?_,?_⟩
  · simpa using (show axis.X (48,-66) ≤ H from h)
  · simp [axis,Diagonal.Y,Diagonal.rawY,Diagonal.wy,Diagonal.sy]

/-- An edge-only explanation independent of the table of multiplier bands.
Larger multiples extend the southern edge by two cells per extra period. -/
theorem from_mark (S m : Nat) (lo : 508723 ≤ S) (hi : S < 509045) (hm : 0 < m) :
    Pass m S ↔ S < 508773 ∧ m = 1 := by
  have wide := (edges S lo hi).multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos positive hm
  have law := solver.tail.powered solver.boundary (by omega) lo hm wide
  change Pass m S ↔ ¬∃ z ∈ marks,
    axis.Reached (depth S + ((m-1:Nat):Int)*2) 48 m z at law
  rw [law]
  simp only [marks,List.mem_singleton,exists_eq_left,reaches]
  unfold depth
  repeat' first | split | omega

/-- The common onset is also proved directly from the extremal mark and
the release edge, independently of the table of multiplier bands. -/
theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 509045 ≤ S := by
  constructor
  · intro all
    have lo := ((passing S).mp ⟨_,_,all 2 (by decide)⟩).1
    apply Nat.le_of_not_lt
    intro hi
    exact absurd ((from_mark S 2 lo hi (by decide)).mp (all 2 (by decide))).2 (by decide)
  exact fun h m hm => released m S hm h

end AtlasFrontier.Gap328
