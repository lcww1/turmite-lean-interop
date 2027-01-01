import Loss1662.Impact

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Sole (T i : Nat) := ∀ j, Removes T i j ↔ j = 22

def Several (T i : Nat) :=
  (∃ j k, j ≠ k ∧ Removes T i j ∧ Removes T i k) ∧
    ∀ m, Removes T i m → m < 39

theorem distinct_options : (book.all fun s => decide
    (s.cuts = [] ∨ s.cuts = [22] ∨ 67 ∈ s.cuts ∨
      ((∃ j ∈ s.cuts, ∃ k ∈ s.cuts, j ≠ k) ∧ ∀ m ∈ s.cuts, 0 < m ∧ m < 39))) = true := by
  decide +kernel

variable {T i : Nat} {s : Span} (c : Entry T)
include c

theorem multiplicity (mem : s ∈ book) (atS : s.Has i) (loss : Loss T i) :
    (Sole T i ↔ s.cuts = [22]) ∧
    (Several T i ↔ s.cuts ≠ [] ∧ s.cuts ≠ [22] ∧ 67 ∉ s.cuts) := by
  obtain ⟨a,g⟩ := validated mem
  have n : 2 ≤ s.ms.length := by rw [constant a atS];exact loss.1
  have test (j : Nat) := removes (m:=j) c a atS (facts g n) n
  have distinct (j k) (d : j ≠ k) (x : Removes T i j) (y : Removes T i k) : ¬ Sole T i :=
    fun p => d (((p j).mp x).trans ((p k).mp y).symm)
  rcases of_decide_eq_true (List.all_eq_true.mp distinct_options _ mem) with e|e|u|⟨⟨j,x,k,y,d⟩,h⟩
  · have no (m) : ¬Removes T i m := by rw [test,e];simp
    exact ⟨iff_of_false (fun p => no _ ((p 22).mpr rfl)) (by simp [e]),
      iff_of_false (fun p => by obtain ⟨_,_,_,q,_⟩ := p.1;exact no _ q) (fun p => p.1 e)⟩
  · have one : Sole T i := by
      intro j;rw [test,e];simp;omega
    exact ⟨iff_of_true one e,iff_of_false
      (fun p => by obtain ⟨_,_,d,x,y⟩ := p.1;exact distinct _ _ d x y one) (fun p => p.2.1 e)⟩
  · have yes : Removes T i 67 := (test _).mpr ⟨by decide,u⟩
    exact ⟨iff_of_false (fun p => (by decide : 67 ≠ 22) ((p _).mp yes)) (fun q => by simp [q] at u),
      iff_of_false (fun p => by have := p.2 _ yes;omega) (fun p => p.2.2 u)⟩
  · have real (j) (v : j ∈ s.cuts) : Removes T i j := by
      obtain ⟨p,q⟩ := h _ v
      exact (test _).mpr ⟨p,by rwa [Nat.min_eq_left (by omega)]⟩
    have ne : s.cuts ≠ [22] := fun q => by simp [q] at x y;omega
    exact ⟨iff_of_false (distinct _ _ d (real _ x) (real _ y)) ne,
      iff_of_true ⟨⟨j,k,d,real _ x,real _ y⟩,fun m v => by have := h _ ((test _).mp v).2;omega⟩
        ⟨fun q => by simp [q] at x,ne,fun u => by have := h _ u;omega⟩⟩

theorem finite_options :
    num (fun i => Loss T i ∧ Sole T i) = 248 ∧ num (fun i => Loss T i ∧ Several T i) = 900 := by
  unfold num
  constructor
  · refine (census (fun s => s.loss && decide (s.cuts = [22])) _ ?_).trans (by decide +kernel)
    intro s mem i h
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,Bool.and_eq_true,← where_loss c mem h]
    exact and_congr_right fun l => (multiplicity c mem h l).1
  · refine (census (fun s => s.loss && decide
      (s.cuts ≠ [] ∧ s.cuts ≠ [22] ∧ 67 ∉ s.cuts)) _ ?_).trans (by decide +kernel)
    intro s mem i h
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,Bool.and_eq_true,← where_loss c mem h]
    exact and_congr_right fun l => (multiplicity c mem h l).2

end AtlasFrontier.LastFailure.Loss1662
