import GapTypes.Slide
import GapTypes.Marked
import GapBlank.Return

/-! Blank LLRL. The two-period interruption begins with an entirely
blank southeast corner ray. The right edge gains a mark two rows
above the corner. A different mark is lost at recovery. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

private theorem profile {r k : Nat} {g : Profile} (mem : g ∈ plan)
    (lo : g.lo ≤ r) (hi : r < g.stop) :
    axis.Edges band.word (256241+r+384*k) (384*2)
      (axis.high g.box+k*axis.u+((2-1:Nat):Int)*axis.u) (axis.low g.box+k*axis.u) := by
  have h := solver.hulls g mem r lo hi
  have e := (Diagonal.edges (a:=axis) (by decide) h).later
    (fun t ht => solver.tail.tr t (by omega)) k
  exact e.multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos solver.tail.positive (by decide)

/-- The whole corner ray is off the path. Its first two cells are
blank in the replay, and the rest lie beyond the frame. -/
theorem empty_ray (S j : Nat) (lo : 256241 ≤ S) :
    (orbit band.word S).symbols (shift (8,8) j (-26,57)) = 0 := by
  have off : axis.idle (shift (8,8) j (-26,57)) := by
    change axis.idle (shift (scale axis.d 2) j (-26,57))
    rw [Diagonal.scaled,Diagonal.line]
    decide
  rw [solver.tail.unchanged off lo,(Comparison.state_at seg256241).2.2]
  match j with
  | 0 | 1 => decide +kernel
  | j+2 =>
    apply ite_eq_right
    simp [grid,window,Window.frame,Frame.Inside,shift]
    omega

theorem first_twelve (r : Nat) (lo : 31 ≤ r) (hi : r < 43) :
    axis.AtCorner band.word (256241+r+384*2) (384*2) (-26,57) 0 ∧
    (orbit band.word (256241+r+384*2)).symbols (-26,59) = 2 ∧
    ¬ Good band.word (256241+r+384*2) (384*2) (8,8) := by
  have e : axis.Edges band.word (256241+r+384*2) (384*2) (-26) 57 :=
    profile (k:=2) (g:=plan[2]) (List.getElem_mem _) lo hi
  refine ⟨⟨e,by decide,empty_ray _ 0 (by omega)⟩,?_,?_⟩
  · rw [solver.tail.unchanged (by decide) (by omega),(Comparison.state_at seg256241).2.2]
    decide +kernel
  intro good
  exact (solver.tail.powered solver.boundary (by omega) (by omega) (by decide : 0 < 2) e).mp
    good ⟨(-26,59),by decide,0,by decide⟩

def DoublePass (S : Nat) := Good band.word S (384*2) (scale (4,4) 2)

theorem double_schedule (i : Nat) :
    DoublePass (256241+i) ↔ (647 ≤ i ∧ i < 799) ∨ 1161 ≤ i := by
  rw [DoublePass,multiples _ _ (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free]
  constructor
  · intro h
    have := h 0 647 (by decide)
    have := h 799 1161 (by decide)
    omega
  rintro h a b mem
  omega

/-- Use both edge laws with explicit witnesses at copy zero. -/
theorem two_edges :
    DoublePass 257039 ∧ ¬ DoublePass 257040 ∧ ¬ DoublePass 257401 ∧ DoublePass 257402 := by
  have start : DoublePass 257039 := (double_schedule 798).mpr (by decide)
  have back : DoublePass 257402 := (double_schedule 1161).mpr (by decide)
  have e₀ : axis.Edges band.word 257039 (384*2) (-27) 57 :=
    profile (r:=30) (k:=2) (g:=plan[1]) (List.getElem_mem _) (by decide) (by decide)
  have e₁ : axis.Edges band.word (257039+1) (384*2) (-26) 57 :=
    profile (r:=31) (k:=2) (g:=plan[2]) (List.getElem_mem _) (by decide) (by decide)
  have e₂ : axis.Edges band.word 257401 (384*2) (-23) 60 :=
    profile (r:=8) (k:=3) (g:=plan[0]) (List.getElem_mem _) (by decide) (by decide)
  have e₃ : axis.Edges band.word (257401+1) (384*2) (-23) 61 :=
    profile (r:=9) (k:=3) (g:=plan[1]) (List.getElem_mem _) (by decide) (by decide)
  refine ⟨start,?_,?_,back⟩
  · apply (solver.tail.loss_iff solver.boundary (by decide) (by decide) (by decide) e₀ e₁ start).mpr
    exact ⟨by decide,(-26,59),by decide,0,by decide⟩
  apply (solver.tail.recovery_iff solver.boundary (by decide) (by decide) (by decide) e₂ e₃ back).mpr
  exact ⟨by decide,(-25,60),by decide,0,by decide⟩

theorem blank_corner_gap :
    Gap DoublePass 256241 257040 ∧
    axis.AtCorner band.word 257040 (384*2) (-26,57) 0 ∧
    (∀ j, (orbit band.word 257040).symbols (shift (8,8) j (-26,57)) = 0) ∧
    (orbit band.word 257040).symbols (-26,59) = 2 := by
  obtain ⟨yes,no,_,again⟩ := two_edges
  obtain ⟨corner,ink,_⟩ := first_twelve 31 (by decide) (by decide)
  exact ⟨⟨⟨798,rfl,yes⟩,no,257402,by decide,again⟩,corner,
    fun j => empty_ray _ j (by decide),ink⟩

end AtlasFrontier.LastFailure.LLRL
