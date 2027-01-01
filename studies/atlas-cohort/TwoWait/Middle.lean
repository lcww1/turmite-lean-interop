import TwoWait.Edges

/-! At the ten intervening starts the intersection is empty before
including any wait. The extra phase readings are unnecessary here. -/
namespace AtlasFrontier.LastFailure.TwoWait
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open Diagonal TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

theorem middle {T i : Nat} (c : ArrivalWithMarks T) (lo : 5310 ≤ i) (hi : i < 5320) :
    Interrupted (test 11) (T+i) ∧ Interrupted (test 12) (T+i) ∧
    ¬ ∃ z, GapBlank.Shared band.word (T+i) 260 axis.d z := by
  have s := solver c
  have bad : (List.range' 11 2).all (fun m =>
      (block m).window axis marks plan 260 5310 5320 false) = true := by decide +kernel
  have live (m : Nat) (a : 11 ≤ m) (b : m ≤ 12) : Interrupted (test m) (T+i) := by
    have ok := List.all_eq_true.mp bookends m (List.mem_range'.mpr ⟨m-11,by omega,by omega⟩)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have no := List.all_eq_true.mp bad m (List.mem_range'.mpr ⟨m-11,by omega,by omega⟩)
    have mem : (block m).Includes m := ⟨Nat.le_refl _,.inr (by simp [block,show m ≠ 24 by omega])⟩
    have pos : 0 < m := by omega
    refine ⟨⟨T+early m,by omega,(s.correct _ pos).mpr ok.1.2⟩,?_,
      ⟨T+18720,by omega,(s.correct _ pos).mpr ok.2⟩⟩
    exact fun yes => Bool.false_ne_true ((Band.window_iff s pos mem no (by omega) lo hi).mp yes)
  refine ⟨live 11 (by decide) (by decide),live 12 (by decide) (by decide),?_⟩
  rintro ⟨z,shared⟩
  let g : Profile := ⟨110,120,⟨428,259,8,16⟩⟩
  have r : i%260 < g.stop := by change i%260 < 120;omega
  have l : g.lo ≤ i%260 := by change 110 ≤ i%260;omega
  have h := (edges (a:=axis) s.phase.positive (s.hulls g (by simp [g,plan]) _ l r)).later
    (fun t ht => s.tail.tr t (by omega)) 20
  rw [show T+i%260+260*20 = T+i by omega] at h
  have e : axis.Edges band.word (T+i) 260 (-219) 468 := h
  have bound (m : Nat) (a : 11 ≤ m) (b : m ≤ 12) : Hit (-219) 468 m (-z.2) z.1 := by
    have pos : 0 < m := by omega
    have d := s.tail.envelope s.boundary (S:=T+i) (by omega) (by omega) pos e Limits dominates
      (shared m pos (live m a b))
    rw [X,Y] at d
    exact d
  obtain ⟨j,u,v,d⟩ := bound 11 (by decide) (by decide)
  obtain ⟨k,x,y,p⟩ := bound 12 (by decide) (by decide)
  unfold Limits at d p
  omega

end AtlasFrontier.LastFailure.TwoWait
