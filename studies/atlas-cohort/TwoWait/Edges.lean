import TwoWait.Tests
import GapBlank.Envelope

/-! Along the south-east drift take X = −y and Y = x. Intersect just
the first two interrupted sweeps to confine the possible common sites. -/
namespace AtlasFrontier.LastFailure.TwoWait
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem X (z : Cell) : axis.X z = -z.2 := by change -z.2 * 1 = _; simp
theorem Y (z : Cell) : axis.Y z = z.1 := by change z.1 * 1 = _; simp

def Limits (x y : Int) :=
  y ≤ 570 ∧ (y ≤ 443 ∨ -198 ≤ x) ∧ (y ≤ 470 ∨ -197 ≤ x) ∧
  (y ≤ 489 ∨ -167 ≤ x) ∧ (y ≤ 500 ∨ -165 ≤ x) ∧ (y ≤ 502 ∨ -161 ≤ x) ∧
  (y ≤ 503 ∨ -156 ≤ x) ∧ (y ≤ 508 ∨ -155 ≤ x) ∧ (y ≤ 515 ∨ -146 ≤ x) ∧
  (y ≤ 518 ∨ -141 ≤ x) ∧ (y ≤ 525 ∨ -111 ≤ x) ∧ (y ≤ 555 ∨ -80 ≤ x)

instance (x y : Int) : Decidable (Limits x y) := by unfold Limits;infer_instance

theorem dominates : ∀ v ∈ marks, ∀ x y, axis.X v ≤ x → y ≤ axis.Y v → Limits x y := by
  have check : (marks.all fun v => decide (Limits (axis.X v) (axis.Y v))) = true := by decide
  intro v mem x y a b
  have h := of_decide_eq_true (List.all_eq_true.mp check v mem)
  unfold Limits at *
  omega

variable {T i m : Nat} {z : Cell} {H L : Int}

def Edged (T i H L) :=
  axis.Edges band.word (T+i) 260 H L ∧
    H = -196 - (low i : Int)*2 ∧ (if i < 5310 then (466:Int) else 468) ≤ L ∧ L ≤ 469

theorem sides (c : ArrivalWithMarks T) (h : Window i) : ∃ H L, Edged T i H L := by
  have ok : ((List.range' 5060 370).all fun t =>
      decide (5310 ≤ t ∧ t < 5320) || plan.any fun g =>
        decide (g.lo ≤ t%260 ∧ t%260 < g.stop ∧
          axis.high g.box + (t/260 : Nat)*axis.u = -196 - (low t : Int)*2 ∧
          (if t < 5310 then (466:Int) else 468) ≤ axis.low g.box + (t/260 : Nat)*axis.u ∧
          axis.low g.box + (t/260 : Nat)*axis.u ≤ 469)) = true := by decide +kernel
  unfold Window at h
  have e := List.all_eq_true.mp ok i (List.mem_range'.mpr ⟨i-5060,by omega,by omega⟩)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at e
  rcases e with no|⟨g,mem,l,u,x,y⟩
  · omega
  have b := (edges (a:=axis) (solver c).phase.positive ((solver c).hulls g mem _ l u)).later
    (fun t ht => (solver c).tail.tr t (by omega)) (i/260)
  rw [Nat.add_assoc,Nat.mod_add_div] at b
  exact ⟨_,_,b,x,y⟩

def Hit (H L : Int) (m : Nat) (x y : Int) :=
  ∃ j : Nat, x ≤ H+((m-1 : Nat) : Int)*2+j*(m*2 : Int) ∧ L+j*(m*2 : Int) ≤ y ∧
    (Limits x y ∨ Limits (x+m*2) (y+m*2))

theorem hit (c : ArrivalWithMarks T) (h : Window i) (hm : 0 < m) (e : Edged T i H L)
    (w : GapBlank.Witness band.word (T+i) 260 axis.d m z) : Hit H L m (-z.2) z.1 := by
  unfold Window at h
  have bound := (solver c).tail.envelope (solver c).boundary
    (S:=T+i) (by omega) (by omega) hm e.1 Limits dominates w
  rw [X,Y] at bound
  exact bound

theorem narrow {x y : Int} (e : Edged T i H L)
    (a : Hit H L (low i) x y) (b : Hit H L (low i+1) x y) :
    466 ≤ y ∧ y ≤ 470 ∧ x = -198 := by
  obtain ⟨_,eh,el,_⟩ := e
  obtain ⟨j,l,r,k⟩ := a
  obtain ⟨n,u,v,d⟩ := b
  unfold low at *
  by_cases hi : i < 5310
  all_goals
    simp only [hi,↓reduceIte,Limits] at *
    omega

end AtlasFrontier.LastFailure.TwoWait
