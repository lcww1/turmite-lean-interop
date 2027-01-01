import GapBlank.Terminal
import TurmiteInterop.Interruptions

/-! Reduce arbitrary intersections to one test. We allow a smaller
lag to succeed earlier without assuming divisibility of multipliers. -/
namespace AtlasFrontier.LastFailure.GapBlank
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale scale_ne)
open TurmiteInterop (Interrupted)
set_option autoImplicit false
attribute [local irreducible] orbit

variable {w : Word} {S p m n : Nat} {d z : Cell}

def Trial (w : Word) (p : Nat) (d : Cell) (m S : Nat) :=
  Good w S (p*m) (scale d m)

def Shared (w : Word) (S p : Nat) (d z : Cell) :=
  ∀ k, 0 < k → Interrupted (Trial w p d k) S → Witness w S p d k z

def First (w : Word) (S p : Nat) (d : Cell) (m : Nat) :=
  0 < m ∧ ¬ Trial w p d m S ∧ ∀ n, 0 < n → ¬ Trial w p d n S → m ≤ n

theorem first_iff (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (h : First w S p d m)
    (later : ∀ n, m ≤ n → Trial w p d n (S+p*n)) :
    Explains w S p d z ↔ Witness w S p d m z := by
  refine ⟨fun all => all _ h.1 h.2.1,?_⟩
  intro hit n hn bad
  have le := h.2.2 n hn bad
  exact nested tr hp hd h.1 le (later _ (Nat.le_refl _)) (later n le) hit

theorem first_exists (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (h : First w S p d m)
    (later : ∀ n, m ≤ n → Trial w p d n (S+p*n)) :
    ∃ z, Explains w S p d z := by
  have bad := mt (Clash.free (multiple tr m) (Nat.mul_pos hp h.1) (scale_ne hd h.1)).mpr h.2.1
  simp only [Classical.not_forall,Classical.not_not] at bad
  obtain ⟨j,z,l,r,hit⟩ := bad
  exact ⟨z,(first_iff tr hp hd h later).mpr ⟨j,l,r,hit⟩⟩

/-- For an initial segment of passing multipliers at each earlier start,
any interruption entails an interruption of the *least* failing multiplier.
Consequently adding every initial wait leaves the intersection unchanged. -/
theorem include_waits (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (h : First w S p d m)
    (later : ∀ n, m ≤ n → Trial w p d n (S+p*n))
    (down : ∀ t < S, ∀ k, m ≤ k → Trial w p d k t → Trial w p d m t)
    (interrupted : ∃ k, 0 < k ∧ Interrupted (Trial w p d k) S) :
    Shared w S p d z ↔ Explains w S p d z := by
  refine ⟨?_,fun all k hk hit => all k hk hit.2.1⟩
  obtain ⟨k,hk,⟨t,lt,pass⟩,fails,_⟩ := interrupted
  have le := h.2.2 k hk fails
  have positive := Nat.mul_pos hp h.1
  exact fun shared => (first_iff tr hp hd h later).mpr (shared m h.1
    ⟨⟨t,lt,down t lt k le pass⟩,h.2.1,_,by omega,later _ (Nat.le_refl _)⟩)

end AtlasFrontier.LastFailure.GapBlank
