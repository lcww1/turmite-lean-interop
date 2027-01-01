import Loss1662.Options

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Common)

/-- Both alternatives are existential. A minimal pair need not have
minimum cardinality among all erasing sets. -/
def Choice (T i : Nat) (a b : Bool) :=
  Loss T i ∧ (HasOne T i ↔ a) ∧ (HasPair T i ↔ b)

def Span.paired (s : Span) :=
  strips.any fun b => decide (b.lo ≤ s.lo ∧ s.stop ≤ b.stop ∧ b.left ≠ [])

def Span.choice (s : Span) (a b : Bool) :=
  s.loss && ((!s.cuts.isEmpty) == a) && (s.paired == b)

theorem sides : (book.all fun s => strips.all fun b =>
    decide (b.stop ≤ s.lo ∨ s.stop ≤ b.lo) ||
    decide (b.erasers = s.cuts ∧ (s.paired = true ↔ b.left ≠ []))) = true := by decide +kernel

variable {i T : Nat} {s : Span} (c : Entry T)
include c

theorem choices (a b : Bool) (mem : s ∈ book) (atS : s.Has i) :
    Choice T i a b ↔ s.choice a b := by
  simp only [Choice,Span.choice,Bool.and_eq_true,beq_iff_eq,← where_loss c mem atS,and_assoc]
  apply and_congr_right
  intro loss
  obtain ⟨q,m,h⟩ := (exactly c).mp loss
  have r := List.all_eq_true.mp (List.all_eq_true.mp sides _ mem) _ m
  simp only [Bool.or_eq_true,decide_eq_true_eq] at r
  unfold Strip.Has at h
  unfold Span.Has at atS
  obtain ⟨d,e⟩ := r.resolve_left (by omega)
  rw [one_iff c m h,pair_iff c m h,d,← e]
  rw [Bool.eq_iff_iff (a:=!s.cuts.isEmpty) (b:=a),Bool.eq_iff_iff (a:=s.paired) (b:=b)]
  simp

theorem choices_count (a b : Bool) :
    num (fun j => Choice T j a b) = total (fun s => s.choice a b) := by
  unfold num
  apply census
  intro r mem j h
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact choices c a b mem h

theorem minimal_selections :
    num (fun j => Choice T j true false) = 1062 ∧
    num (fun j => Choice T j true true) = 240 ∧
    num (fun j => Choice T j false true) = 360 ∧
    num (fun j => Choice T j false false) = 0 := by
  simp only [choices_count c]
  decide +kernel

theorem unbounded :
    num (fun j => Loss T j ∧ ∀ k, ∃ m, k ≤ m ∧ Removes T j m) = 154 := by
  unfold num
  refine (census (fun s => s.loss && decide (67 ∈ s.cuts)) _ ?_).trans (by decide +kernel)
  intro r mem j h
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Bool.and_eq_true,← where_loss c mem h]
  apply and_congr_right
  intro loss
  obtain ⟨a,g⟩ := validated mem
  have n : 2 ≤ r.ms.length := by rw [constant a h];exact loss.1
  have eq (m) (u : 67 ≤ m) : Removes T j m ↔ 67 ∈ r.cuts := by
    rw [removes c a h (facts g n) n,Nat.min_eq_right u]
    exact ⟨And.right, fun o => ⟨by omega,o⟩⟩
  constructor
  · intro f;obtain ⟨m,u,v⟩ := f 67; exact (eq m u).mp v
  exact fun g k => ⟨max k 67,by omega,(eq _ (by omega)).mpr g⟩

end AtlasFrontier.LastFailure.Loss1662
