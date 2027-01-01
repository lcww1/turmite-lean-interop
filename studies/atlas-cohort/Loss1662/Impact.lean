import Loss1662.Statistics

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Common)

/-- Record whether any site survives all waits, and whether any shared
site is removed. With both flags false there were no shared sites. -/
def Impact (T i : Nat) (kept removed : Bool) :=
  Overlap (T+i) ∧ ((∃ z, Explains T i z) ↔ kept) ∧
    ((∃ z, Common T i z ∧ ¬Explains T i z) ↔ removed)

def Span.impact (s : Span) (a b : Bool) :=
  decide (2 ≤ s.ms.length) && ((!s.kept.isEmpty) == a) &&
    (s.shared.any (fun z => decide (z ∉ s.kept)) == b)

variable {T i : Nat} {s : Span} (c : Entry T)
include c

theorem impact_iff (a b : Bool) (mem : s ∈ book) (atS : s.Has i) :
    Impact T i a b ↔ s.impact a b := by
  obtain ⟨v,g⟩ := validated mem
  simp only [Impact,overlap c,← constant v atS,Span.impact,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,and_assoc]
  apply and_congr_right
  intro n
  have f := facts g n
  have yes : (∃ z, z ∈ s.kept) ↔ s.kept ≠ [] :=
    ⟨by rintro ⟨_,h⟩ e;simp [e] at h,List.exists_mem_of_ne_nil _⟩
  rw [Bool.eq_iff_iff (a:=!s.kept.isEmpty) (b:=a),
    Bool.eq_iff_iff (a:=s.shared.any fun z => decide (z ∉ s.kept)) (b:=b)]
  simp only [common c v atS f n,explains c v atS f n,List.any_eq_true,decide_eq_true_eq,yes]
  simp

theorem impact_count (a b : Bool) :
    num (fun i => Impact T i a b) = total (fun s => s.impact a b) := by
  unfold num
  apply census
  intro s mem j h
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact impact_iff c a b mem h

theorem starts :
    num (fun i => Overlap (T+i)) = 12270 ∧
    num (fun i => Impact T i false false) = 3738 ∧
    num (fun i => Impact T i true false) = 6858 ∧
    num (fun i => Impact T i true true) = 12 ∧
    num (fun i => Impact T i false true) = 1662 := by
  refine ⟨?_,?_⟩
  · unfold num
    refine (census (fun s => decide (2 ≤ s.ms.length)) _ ?_).trans totals.2.2.1
    intro s mem i h
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,overlap c,constant (validated mem).1 h]
  simp only [impact_count c]
  decide +kernel

end AtlasFrontier.LastFailure.Loss1662
