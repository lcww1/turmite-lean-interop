module

public import Init

/-! Interruptions of a time-dependent test. A failure during the initial
wait or after the last success does not qualify. All offsets below are
relative to the same reference clock T. -/
@[expose] public section
namespace TurmiteInterop
set_option autoImplicit false

def Interrupted (P : Nat → Prop) (s : Nat) : Prop :=
  (∃ t, t < s ∧ P t) ∧ ¬ P s ∧ ∃ u, s < u ∧ P u

namespace Interruptions

abbrev Intervals := List (Nat × Nat)

/-- The right endpoints are exclusive. Intervals may overlap. -/
def contains (xs : Intervals) (i : Nat) : Bool :=
  xs.any fun e => decide (e.1 ≤ i ∧ i < e.2)

theorem contains_iff {xs : Intervals} {i : Nat} :
    contains xs i = true ↔ ∃ e ∈ xs, e.1 ≤ i ∧ i < e.2 := by
  simp [contains]

def valid (first stop : Nat) (xs : Intervals) : Bool :=
  decide (first ≤ stop) && xs.all fun e =>
    decide (first < e.1 ∧ e.1 < e.2 ∧ e.2 ≤ stop)

variable {first stop T : Nat} {xs : Intervals} {P : Nat → Prop}

theorem bounds (ok : valid first stop xs = true) {i : Nat}
    (h : contains xs i = true) : first < i ∧ i < stop := by
  obtain ⟨e,mem,lo,hi⟩ := contains_iff.mp h
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have := ok.2 e mem
  omega

/-- Check a schedule against the semantics of P separately. The proof
needs only a first success, a later success and the failure intervals. -/
theorem of_schedule (ok : valid first stop xs = true)
    (test : ∀ t, P t ↔ T + first ≤ t ∧ contains xs (t-T) = false) (s : Nat) :
    Interrupted P s ↔ T ≤ s ∧ contains xs (s-T) = true := by
  constructor
  · rintro ⟨⟨t,lt,passed⟩,no,_⟩
    have := ((test t).mp passed).1
    refine ⟨by omega,?_⟩
    cases eq : contains xs (s-T) with
    | true => rfl
    | false => exact (no ((test s).mpr ⟨by omega,eq⟩)).elim
  · rintro ⟨lo,h⟩
    have := bounds ok h
    have free (j : Nat) (edge : j = first ∨ j = stop) : P (T+j) := by
      rw [test,Nat.add_sub_cancel_left]
      have hle : first ≤ stop := by omega
      refine ⟨by omega,?_⟩
      cases e : contains xs j with
      | false => rfl
      | true => have := bounds ok e; omega
    exact ⟨⟨T+first,by omega,free _ (.inl rfl)⟩,
      fun yes => by have := ((test s).mp yes).2; simp [h] at this,
      ⟨T+stop,by omega,free _ (.inr rfl)⟩⟩

/-- One parameter contributes at most once, even if it has more than
one interval containing this start. -/
def active (rows : Nat → Intervals) (candidates : List Nat) (i : Nat) :=
  candidates.filter fun m => contains (rows m) i

theorem at_most {rows : Nat → Intervals} {candidates : List Nat}
    (distinct : candidates.Nodup) (i : Nat) :
    (active rows candidates i).Nodup ∧
    (active rows candidates i).length ≤ candidates.length :=
  ⟨distinct.filter _,List.length_filter_le _ _⟩

end Interruptions
end TurmiteInterop
