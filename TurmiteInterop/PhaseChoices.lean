module

public import TurmiteInterop.PathSpectrum

/-!
# Phase choices in one translated block

A group can occur several times in the block. Testing all positions is
equivalent to testing one representative of each group. On an ambiguous
group the choices at successive sites encode an arbitrary sequence.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

/-- At least two different initial phases realize every required turn. -/
def Ambiguous (w : Word) (s : State) (z : Cell) :=
  ∃ a b, Fits w s z a ∧ Fits w s z b ∧ a ≠ b

def Eventual (S : Nat → Prop) (d : Nat) : Prop :=
  ∃ Q, ∀ q, Q ≤ q → (S q ↔ S (q+d))

variable {w : Word} {s r : State} {K t u d : Nat}
namespace Plan
variable (h : Plan w s)

/-- Test a single p-step block after clearing the transient. -/
def Flexible (K : Nat) : Prop :=
  ∃ t, K ≤ t ∧ t < K+h.p ∧ Ambiguous w s (pos w s t)

/-- Finite window for each sitewise test. No visits to the tested site
are possible outside the displayed interval. -/
theorem fits_window (c : h.Clear K) (ht : K ≤ t) (a : Nat) :
    Fits w s (pos w s t) a ↔ a < w.turns.length ∧
    ∀ j : Fin (t+horizon h.p h.v+1), pos w s j.val = pos w s t →
      letter w ((a + rank (pos w s) (pos w s t) j.val) % w.turns.length) =
        letter w (old w s j.val) := by
  constructor
  · exact fun f => ⟨f.1,fun j => f.2 j.val⟩
  · rintro ⟨b,f⟩
    refine ⟨b,fun j e => ?_⟩
    have low := c.1
    have bound : j ≤ t+horizon h.p h.v := by
      by_cases k : t ≤ j
      · exact return_lag h.tr h.positive h.moves (by omega) k e
      · omega
    exact f ⟨j,by omega⟩ e

/-- No ambiguity in one block implies uniqueness uniformly on the whole tail. -/
theorem rigid (c : h.Clear K) (no : ¬ h.Flexible K) {t : Nat} (ht : K ≤ t) :
    ¬ Ambiguous w s (pos w s t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro e
    by_cases b : t < K+h.p
    · exact no ⟨t,ht,b,e⟩
    have hp := h.positive
    apply ih (t-h.p) (by omega) (by omega)
    unfold Ambiguous at e ⊢
    rw [← h.fits_shift c (t := t-h.p) (by omega), Nat.sub_add_cancel (by omega)]
    exact e

/-- A single cut works simultaneously for every compatible initial tape. -/
theorem uniform (c : h.Clear K) (no : ¬ h.Flexible K)
    (ok : Valid w r) (path : Follows w s r) : Repeats w r K h.p h.v := by
  intro t ht
  have low := c.1
  have fit := (follows_iff (s := s) ok (congrFun path.2 0) path.1).mp path
  have left := fit (pos w s (t+h.p))
  rw [h.fits_shift c ht] at left
  have eq : r.symbols (pos w s (t+h.p)) = r.symbols (pos w s t) :=
    Classical.byContradiction fun ne => h.rigid c no ht ⟨_,_,left,fit _,ne⟩
  rw [path.2,headings path,headings path]
  refine ⟨h.tr t (by omega),moved_heading h.tr (by omega),?_⟩
  simpa only [Nat.mul_one] using (h.read_blocks c ok path ht 1).mpr (by simpa using eq)

def ray (u i : Nat) : Cell := pos w s (u+h.p*i)

theorem ray_shift (hu : h.N ≤ u) (i j : Nat) :
    h.ray u (i+j) = shift (scale h.v j) (h.ray u i) := by
  unfold ray
  rw [Nat.mul_add,← Nat.add_assoc,iterate h.tr j _ (by omega)]

theorem ray_inj (hu : h.N ≤ u) {i j : Nat} (e : h.ray u i = h.ray u j) : i = j := by
  unfold ray at e
  rw [iterate h.tr i u hu,iterate h.tr j u hu] at e
  apply scale_inj h.moves
  simp only [shift,Prod.mk.injEq] at e
  apply Prod.ext <;> omega

theorem ray_choices (c : h.Clear K) (hu : K ≤ u) (i : Nat) :
    Fits w s (h.ray u i) = Fits w s (pos w s u) := by
  induction i with
  | zero => simp [ray]
  | succ i ih =>
    unfold ray at *
    rw [Nat.mul_succ,← Nat.add_assoc,h.fits_shift c (by omega),ih]

/-- Off the chosen ray use a representative depending only on the
admissible set. Equal sets give the same phase by proof irrelevance. -/
private noncomputable def select (P : Nat → Prop) (has : ∃ a, P a) : Nat :=
  Classical.choose has

private noncomputable def base (h : Plan w s) (z : Cell) :=
  select (Fits w s z) ⟨_,reference h.valid z⟩

private theorem base_shift (c : h.Clear K) (ht : K ≤ t) :
    h.base (pos w s (t+h.p*d)) = h.base (pos w s t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← ih]
    unfold base
    simp only [h.fits_shift c (t := t+h.p*d) (by omega)]

open Classical in
private noncomputable def decorate (u : Nat) (f : Nat → Nat) (z : Cell) : Nat :=
  if g : ∃ i, h.ray u i = z then f (Classical.choose g) else h.base z

private theorem on_ray (hu : h.N ≤ u) (f : Nat → Nat) (i : Nat) :
    h.decorate u f (h.ray u i) = f i := by
  have g : ∃ j, h.ray u j = h.ray u i := ⟨i,rfl⟩
  rw [decorate,dite_eq_left g,h.ray_inj hu (Classical.choose_spec g)]

private theorem paint_fits (c : h.Clear K) (hu : K ≤ u) (f : Nat → Nat)
    (fit : ∀ i, Fits w s (pos w s u) (f i)) (z : Cell) :
    Fits w s z (h.decorate u f z) := by
  unfold decorate
  split
  next g =>
    have eq := Classical.choose_spec g
    have key := h.ray_choices c hu (Classical.choose g)
    rw [eq] at key
    rw [key]; exact fit _
  next =>
    exact Classical.choose_spec (show ∃ a, Fits w s z a from ⟨_,reference h.valid z⟩)

/-- Write any sequence on one admissible ray. Its eventual periods
are precisely the multipliers of the original period. -/
theorem realize (c : h.Clear K) (hu : K ≤ u) (f : Nat → Nat)
    (fit : ∀ i, Fits w s (pos w s u) (f i)) :
    ∃ r, Valid w r ∧ Follows w s r ∧ (∀ i, r.symbols (h.ray u i) = f i) ∧
      ∀ d, h.InitialPeriod r d ↔ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  let r := {s with symbols := h.decorate u f}
  have fz : ∀ z, Fits w s z (r.symbols z) := h.paint_fits c hu f fit
  have ok : Valid w r := fun z => (fz z).1
  have low := c.1
  have onRay : ∀ i, r.symbols (h.ray u i) = f i := h.on_ray (by omega) f
  refine ⟨r,ok,(follows_iff (s := s) ok rfl rfl).mpr fz,onRay,fun d => ?_⟩
  constructor
  · rintro ⟨A,bits⟩
    refine ⟨A,fun i hi => ?_⟩
    rw [← onRay,← onRay,ray,ray, Nat.mul_add,← Nat.add_assoc]
    exact bits _ (by have := Nat.le_mul_of_pos_left i h.positive; omega)
  · rintro ⟨Q,period⟩
    obtain ⟨A,_,away⟩ := avoids h.tr h.positive h.moves
      ((List.range (Q+d)).map (h.ray u))
    refine ⟨max K A,fun t ht => ?_⟩
    have late : ∀ j i, t ≤ j → pos w s j = h.ray u i → Q+d ≤ i := by
      intro j i hj eq
      exact Nat.le_of_not_gt fun lt => away j (by omega)
        (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,eq.symm⟩)
    by_cases b : ∃ i, h.ray u i = pos w s t
    · obtain ⟨i,e⟩ := b
      have l := late t i (by omega) e.symm
      rw [iterate h.tr d _ (by omega),← e,← h.ray_shift (by omega),onRay,onRay,period i (by omega)]
    · have miss : ¬ ∃ i, h.ray u i = pos w s (t+h.p*d) := by
        rintro ⟨i,eq⟩
        have l := late _ i (by omega) eq.symm
        apply b
        refine ⟨i-d,shift_injective (scale h.v d) ?_⟩
        rw [← h.ray_shift (by omega), Nat.sub_add_cancel (by omega),eq,iterate h.tr d _ (by omega)]
      change h.decorate u f _ = h.decorate u f _
      rw [decorate,dite_eq_right miss,decorate,dite_eq_right b,h.base_shift c (by omega)]

end Plan
end TurmiteInterop.Itinerary
