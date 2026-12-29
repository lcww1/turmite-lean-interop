module

public import TurmiteInterop.Itinerary

/-!
# Transport of chronological visits

Tim McNamara's multicolour footprint argument uses the chronological
grouping by drift found in Atharva Jillhewar's classical-ant criterion.
Here the order-preserving bijection is the time shift itself. It transports
*all* compatible phases on arbitrary tapes.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

/-- A realized translating path with the least positive translating lag. -/
structure Plan (w : Word) (s : State) where
  N : Nat
  p : Nat
  v : Cell
  valid : Valid w s
  positive : 0 < p
  moves : v ≠ (0,0)
  tr : Translates w s N p v
  minimal : ∀ q, PosPeriod w s q → p ≤ q

variable {w : Word} {s r : State} {p N : Nat} {v : Cell}

/-- There is no extra least-period or footprint assumption on a highway. -/
theorem plan_exists (ok : Valid w s) (h : Highway w s) : Nonempty (Plan w s) := by
  obtain ⟨N,p,v,hp,hv,tr⟩ := h
  have has : PosPeriod w s p := ⟨hp,v,hv,N,tr⟩
  clear tr hp hv N v
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases least : ∀ q, PosPeriod w s q → p ≤ q
    · obtain ⟨a,v,b,N,c⟩ := has
      exact ⟨⟨N,p,v,ok,a,b,c,least⟩⟩
    · apply Classical.byContradiction
      intro no
      exact least (fun q hq => Nat.le_of_not_gt (fun lt => no (ih q lt hq)))

theorem moved_heading (tr : Translates w s N p v) {t : Nat} (ht : N < t) :
    dir w s (t+p) = dir w s t := by
  cases t with
  | zero => omega
  | succ t =>
    have e := tr (t+1) (by omega)
    rw [show t+1+p = t+p+1 by omega, next_pos, next_pos w s t,
      tr t (by omega), ← shift_neighbour] at e
    rw [show t+1+p = t+p+1 by omega]
    exact direction_inj e

theorem moved_turn (tr : Translates w s N p v) {t : Nat} (ht : N < t) :
    letter w (old w s (t+p)) = letter w (old w s t) := by
  have h := moved_heading tr (t := t+1) (by omega)
  rw [show t+1+p = t+p+1 by omega, next_dir, next_dir w s t, moved_heading tr ht] at h
  exact turn_inj h

private theorem rank_zero {X : Nat → Cell} {z : Cell} (t : Nat)
    (away : ∀ u, u < t → X u ≠ z) : rank X z t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rank, ite_eq_right (Ne.symm (away t (by omega)))]
    exact ih (fun _ h => away _ (by omega))

namespace Plan
variable (h : Plan w s) {K : Nat}

/-- Beyond this cut neither member of a translated pair has any
unmatched early visits. This condition concerns positions only. -/
def Clear (K : Nat) : Prop :=
  h.N < K ∧ ∀ t, K ≤ t → ∀ u, u ≤ h.N+h.p → pos w s u ≠ pos w s t

/-- An explicit sufficient cut, requiring only the positional onset and lag. -/
theorem clear_bound : h.Clear (h.N + (h.N+h.p+1)*h.p) := by
  have posP := h.positive
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) posP),
    fun _ ht _ hu => prefix_escape h.tr h.positive h.moves ht hu⟩

theorem clear_exists : ∃ K, h.Clear K := ⟨_, h.clear_bound⟩

theorem rank_shift (c : h.Clear K) {t : Nat} (ht : K ≤ t)
    {u : Nat} (hu : h.N < u) :
    rank (pos w s) (pos w s (t+h.p)) (u+h.p) = rank (pos w s) (pos w s t) u := by
  have low := c.1
  induction (show h.N+1 ≤ u from hu) with
  | refl =>
    rw [rank_zero _ (fun i hi => c.2 (t+h.p) (by omega) i (by omega)),
        rank_zero _ (fun i hi => c.2 t ht i (by omega))]
  | @step u le ih =>
    rw [show u+1+h.p = u+h.p+1 by omega, rank, rank, ih le,
      h.tr t (by omega),h.tr u (by omega)]
    have eq : ∀ a b, shift h.v a = shift h.v b ↔ a = b :=
      fun _ _ => ⟨shift_injective _,congrArg _⟩
    simp only [eq]

/-- The list of admissible initial phases is transported intact, even
when the reference reads themselves are aperiodic. -/
theorem fits_shift (c : h.Clear K) {t : Nat} (ht : K ≤ t) :
    Fits w s (pos w s (t+h.p)) = Fits w s (pos w s t) := by
  have low := c.1
  funext a
  apply propext
  constructor
  · rintro ⟨valid,fit⟩
    refine ⟨valid,fun u eq => ?_⟩
    have hu : h.N < u := Nat.lt_of_not_le (fun b => c.2 t ht u (by omega) eq)
    have m := fit (u+h.p) (by rw [h.tr u (by omega),h.tr t (by omega),eq])
    rwa [h.rank_shift c ht hu, moved_turn h.tr hu] at m
  · rintro ⟨valid,fit⟩
    refine ⟨valid,fun j eq => ?_⟩
    have hj : h.N+h.p < j :=
      Nat.lt_of_not_le (fun b => c.2 (t+h.p) (by omega) j b eq)
    obtain ⟨u,rfl⟩ : ∃ u, j = u+h.p := ⟨j-h.p,by omega⟩
    rw [h.rank_shift c ht (by omega), moved_turn h.tr (by omega)]
    rw [h.tr u (by omega),h.tr t (by omega)] at eq
    exact fit u (shift_injective _ eq)

/-- Initial phases are recoverable from their read at any common visit rank. -/
theorem cancel_phase {a b n : Nat} (ha : a < n) (hb : b < n) (k : Nat)
    (e : (a+k)%n = (b+k)%n) : a = b := by
  have g := Nat.add_mod_eq_add_mod_right (n - k%n) e
  rw [Nat.add_assoc,Nat.add_assoc b,← Nat.add_mod_mod, ← Nat.add_mod_mod b,
    ← Nat.mod_add_mod k n, show k%n+(n-k%n) = n by have := Nat.mod_lt k (by omega : 0 < n); omega,
    Nat.mod_self,Nat.add_zero,Nat.add_zero,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at g
  exact g

theorem rank_blocks (c : h.Clear K) {t : Nat} (ht : K ≤ t) (d : Nat) :
    rank (pos w s) (pos w s (t+h.p*d)) (t+h.p*d) = rank (pos w s) (pos w s t) t := by
  have low := c.1
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h.rank_shift c (by omega) (by omega), ih]

theorem read_blocks (c : h.Clear K) (ok : Valid w r) (path : Follows w s r)
    {t : Nat} (ht : K ≤ t) (d : Nat) :
    old w r (t+h.p*d) = old w r t ↔
      r.symbols (pos w s (t+h.p*d)) = r.symbols (pos w s t) := by
  rw [read_rank ok path.2, read_rank ok path.2, h.rank_blocks c ht]
  exact ⟨cancel_phase (ok _) (ok _) _,fun e => by rw [e]⟩

end Plan
end TurmiteInterop.Itinerary
