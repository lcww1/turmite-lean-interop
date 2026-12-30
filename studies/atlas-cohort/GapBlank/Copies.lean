import GapBlank.LLRL
import GapTypes.Blocker
import GapTypes.Marked

/-! The same idle mark causes both base-period interruptions of blank LLRL.
In the earlier one the original tight box misses the mark entirely. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

private theorem east_south (r : Nat) (lo : 77 ≤ r) (hi : r < 229) :
    axis.Edges band.word (256241+r) 384 (-37) 50 := by
  obtain ⟨g,mem,l,h⟩ := solver.cover r (by omega)
  have ok : (plan.all fun a => decide
      (a.stop ≤ 77 ∨ 229 ≤ a.lo ∨ axis.high a.box = -37 ∧ axis.low a.box = 50)) = true :=
    by decide +kernel
  have eq := of_decide_eq_true (List.all_eq_true.mp ok g mem)
  obtain ⟨x,y⟩ := (eq.resolve_left (by omega)).resolve_left (by omega)
  rw [← x,← y]
  exact Diagonal.edges (by decide) (solver.hulls g mem r l h)

theorem two_corners (r : Nat) (lo : 77 ≤ r) (hi : r < 229) :
    axis.AtCorner band.word (256241+r) 384 (-37,50) 0 ∧
    axis.AtCorner band.word (256241+r+384) 384 (-33,54) 2 := by
  have e := east_south r lo hi
  have f := e.later (fun t ht => solver.tail.tr t (by omega)) 1
  refine ⟨⟨e,by decide,?_⟩,⟨f,by decide,?_⟩⟩ <;>
    rw [solver.tail.unchanged (by decide) (by omega),(Comparison.state_at seg256241).2.2] <;>
    decide +kernel

private theorem clear {z : Cell} (off : axis.idle z) (x : axis.X z ≤ -37) (y : 50 ≤ axis.Y z) :
    (orbit band.word 256241).symbols z = 0 := by
  let P : Panel := ⟨-40,50,4,4⟩
  have ok : (P.cells.all fun v =>
      decide (¬ axis.idle v ∨ grid.read at256241.board v = 0)) = true := by decide +kernel
  have inside : P.Inside z := by
    simp [axis,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,P,Panel.Inside] at *
    omega
  rw [(Comparison.state_at seg256241).2.2]
  exact (of_decide_eq_true (List.all_eq_true.mp ok z (P.covers inside))).resolve_left
    (fun nope => nope off)

/-- At these residues the mark is in exactly one copy in each of the first
two cycles, then absent from the whole sweep. Both indices start at zero. -/
theorem copy_cycle (r k j : Nat) (lo : 77 ≤ r) (hi : r < 229) (z : Cell) :
    axis.Blocker band.word (256241+r+384*k) 384 1 j z ↔
    k+j = 1 ∧ z = (-33,54) := by
  have e := (east_south r lo hi).later (fun t ht => solver.tail.tr t (by omega)) k
  rw [solver.tail.blocker_iff (by omega) (by omega) (by decide : 0 < 1) e]
  constructor
  · rintro ⟨off,ink,q,x,y⟩
    obtain ⟨a,mem,left,up⟩ := solver.boundary.dominates z q off ink
    have reach : a ∈ marks.filter (axis.reaches (-37) 50 1) := by
      refine List.mem_filter.mpr ⟨mem,?_⟩
      rw [Diagonal.reaches_iff solver.tail.pos (by decide)]
      refine ⟨k+j,?_⟩
      change axis.X z ≤ -37+k*4+j*(1*4) at x
      change 50+k*4+j*(1*4) ≤ axis.Y z at y
      change axis.X a ≤ -37+((k+j:Nat):Int)*(1*4) ∧ 50+((k+j:Nat):Int)*(1*4) ≤ axis.Y a
      omega
    rw [show marks.filter (axis.reaches (-37) 50 1) = [(-33,54)] by decide +kernel,
      List.mem_singleton] at reach
    subst a
    change axis.X z ≤ -37+k*4+j*(1*4) at x
    change 50+k*4+j*(1*4) ≤ axis.Y z at y
    change -33 ≤ axis.X z at left
    change axis.Y z ≤ 54 at up
    by_cases none : k+j = 0
    · exact (ink (clear off (by omega) (by omega))).elim
    refine ⟨by omega,Prod.ext ?_ ?_⟩ <;>
      simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
        Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at x y left up ⊢ <;> omega
  rintro ⟨add,rfl⟩
  refine ⟨by decide,(solver.boundary.marked _ (by decide)).2,by decide,?_⟩
  change (-33 : Int) ≤ -37+(k:Int)*4+(j:Int)*(1*4) ∧ 50+(k:Int)*4+(j:Int)*(1*4) ≤ (54 : Int)
  omega

/-- Exact physical blockers on the separated side at every base-lag start
after its first success, using the clock measured from blank. -/
theorem copies (S j : Nat) (late : 256284 ≤ S) (z : Cell) :
    axis.Blocker band.word S 384 1 j z ↔ z = (-33,54) ∧
      ((256318 ≤ S ∧ S < 256470 ∧ j = 1) ∨ (256702 ≤ S ∧ S < 256854 ∧ j = 0)) := by
  by_cases first : 256318 ≤ S ∧ S < 256470
  · have hit := copy_cycle (S-256241) 0 j (by omega) (by omega) z
    rw [show 256241+(S-256241)+384*0=S by omega] at hit
    rw [hit,and_comm]
    exact and_congr_right fun _ => by omega
  by_cases second : 256702 ≤ S ∧ S < 256854
  · have hit := copy_cycle (S-256625) 1 j (by omega) (by omega) z
    rw [show 256241+(S-256625)+384*1=S by omega] at hit
    rw [hit,and_comm]
    exact and_congr_right fun _ => by omega
  have yes : Good band.word S 384 (4,4) := (starts S).mpr (by omega)
  refine iff_of_false ?_ (by omega)
  rintro ⟨off,ink,V,hull,v,hv,rfl⟩
  obtain ⟨B,b⟩ := yes
  rw [solver.tail.unchanged off (by omega)] at ink
  apply ink
  apply solver.tail.absent (m:=1) (by omega) b off
  exact ⟨v,j,hull.minimal _ (panel_closed _) b.inside _ hv,rfl⟩

end AtlasFrontier.LastFailure.LLRL
