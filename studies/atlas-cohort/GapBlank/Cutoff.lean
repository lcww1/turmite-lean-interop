import GapBlank.Limit
import Corner.Permanent
import LastFailure.Gaps

/-! The stable schedule is a single nonempty final interval of starts. -/
namespace AtlasFrontier.LastFailure.GapBlank
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false

private theorem least (P : Nat → Prop) (k : Nat) (h : P k) :
    ∃ E, P E ∧ ∀ t, P t → E ≤ t := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases prev : ∃ t, t < k ∧ P t
    · obtain ⟨t,lt,ht⟩ := prev
      exact ih t lt ht
    exact ⟨k,h,fun t ht => Nat.le_of_not_lt (fun lt => prev ⟨t,lt,ht⟩)⟩

variable {w : Word} {T p m : Nat} {d : Cell} {V : Panel}
attribute [local irreducible] orbit

/-- The eventual success time common to all multipliers is the exact
first successful start for every sufficiently large multiplier. -/
theorem threshold (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (hist : Hull w 0 (T+p) V) :
    ∃ E, T ≤ E ∧ E ≤ T+p*(2*(T+p)) ∧
      (∀ S, E ≤ S → ∀ n, 0 < n → Good w S (p*n) (scale d n)) ∧
      ∀ m, 0 < m → max V.width V.height ≤ m → ∀ S, T ≤ S →
        (Good w S (p*m) (scale d m) ↔ E ≤ S) := by
  let P := fun R => T ≤ R ∧ ∀ S, R ≤ S → ∀ n, 0 < n → Good w S (p*n) (scale d n)
  have existsAt : P (T+p*(2*(T+p))) := by
    refine ⟨by omega,?_⟩
    intro S lo n hn
    obtain ⟨U,u⟩ := hull_exists w S (Nat.mul_pos hp hn)
    exact ⟨U,Rectangle.permanent tr hp hd lo hn u⟩
  obtain ⟨E,⟨early,all⟩,minimal⟩ := least P _ existsAt
  refine ⟨E,early,minimal _ existsAt,all,?_⟩
  intro m hm big S lo
  exact ⟨fun ok => minimal S ⟨lo,fun _ hs _ hn => permanent tr hp hd hist big hm lo ok hs hn⟩,
    fun late => all S late m hm⟩

theorem no_late_gap (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (hist : Hull w 0 (T+p) V) (hm : 0 < m) (big : max V.width V.height ≤ m) (S : Nat) :
    ¬ Gap (fun s => Good w s (p*m) (scale d m)) T S := by
  rintro ⟨⟨j,rfl,ok⟩,bad,_⟩
  exact bad (permanent tr hp hd hist big hm (by omega) ok (by omega) hm)

end AtlasFrontier.LastFailure.GapBlank
