module

public import TurmiteInterop.VisitCount

/-! How many turns of a cyclic word does a finite path from blank fix?
Only the greatest number of departures from any one site matters. The
comparison allows different word lengths and arbitrary wraparound. -/
@[expose] public section
namespace TurmiteInterop.Itinerary
set_option autoImplicit false

def TurnPrefix (w u : Word) (k : Nat) : Prop :=
  ∀ i, i < k → letter w (i % w.turns.length) = letter u (i % u.turns.length)

def SamePath (w u : Word) (n : Nat) : Prop :=
  ∀ t, t ≤ n → pos w blank t = pos u blank t

variable {w u : Word} {n k : Nat}

/-- The turn of the reference word at a departure depends on its rank
modulo the alphabet size. The earlier positions suffice to evaluate it. -/
private theorem digit {X : Nat → Cell} {t : Nat}
    (e : ∀ i, i ≤ t → pos u blank i = X i) :
    old u blank t = rank X (X t) t % u.turns.length := by
  change ink u blank t (pos u blank t) = _
  rw [e t (Nat.le_refl t),ink_rank (X:=X) (valid_blank u) (fun i lt => e i (by omega))]
  simp [blank]

theorem SamePath.heading (p : SamePath w u n) {t : Nat} (h : t ≤ n) :
    dir w blank t = dir u blank t := by
  cases t with
  | zero => rfl
  | succ t =>
    have d := p (t+1) h
    rw [next_pos,next_pos u,p t (by omega)] at d
    exact direction_inj d

theorem SamePath.rank_eq (p : SamePath w u n) (z : Cell) {t : Nat} (h : t ≤ n) :
    rank (pos w blank) z t = rank (pos u blank) z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rank,rank,p t (by omega),ih (by omega)]

private theorem before {X : Nat → Cell} {z : Cell} {a b : Nat} (le : a ≤ b) :
    rank X z a ≤ rank X z b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

/-- A single cell with k departures forces agreement through turn k−1. -/
theorem SamePath.forces (p : SamePath w u n) {z : Cell} (seen : k ≤ rank (pos w blank) z n) :
    TurnPrefix w u k := by
  intro i lt
  obtain ⟨t,h,age⟩ := occurs_rank (Nat.lt_of_lt_of_le lt seen)
  have early : t < n := Nat.lt_of_not_ge fun le => by
    have := before (X:=pos w blank) (z:=z) le
    omega
  have eq := p.heading (t:=t+1) early
  rw [next_dir,next_dir u,p.heading (Nat.le_of_lt early),
    digit (X:=pos w blank) (u:=w) (fun _ _ => rfl),
    digit (X:=pos w blank) (u:=u) (fun i hi => (p i (by omega)).symm),h,age] at eq
  exact turn_inj eq

/-- Only the ranks on the reference trajectory have to be bounded. -/
theorem TurnPrefix.suffices_for (c : TurnPrefix w u k)
    (cap : ∀ t, t < n → rank (pos w blank) (pos w blank t) t < k) :
    SamePath w u n := by
  induction n with
  | zero =>
    intro t le
    obtain rfl : t = 0 := by omega
    rfl
  | succ n ih =>
    have prior := ih (fun t h => cap t (by omega))
    have hd := prior.heading (Nat.le_refl n)
    have next : dir w blank (n+1) = dir u blank (n+1) := by
      rw [next_dir,next_dir u,hd,
        digit (X:=pos w blank) (u:=w) (fun _ _ => rfl),
        digit (X:=pos w blank) (u:=u) (fun i hi => (prior i hi).symm),c _ (cap n (by omega))]
    intro t le
    by_cases h : t ≤ n
    · exact prior t h
    obtain rfl : t = n+1 := by omega
    rw [next_pos,next_pos u,prior n (Nat.le_refl _),next]

/-- Equality of paths through landing n is equivalent to equality of
the first k periodic turns, when the largest departure count is k. -/
theorem samePath_iff (maximal : ∃ z, rank (pos w blank) z n = k)
    (cap : ∀ t, t < n → rank (pos w blank) (pos w blank t) t < k) :
    SamePath w u n ↔ TurnPrefix w u k := by
  obtain ⟨z,h⟩ := maximal
  exact ⟨fun p => p.forces (z:=z) (Nat.le_of_eq h.symm),fun c => c.suffices_for cap⟩

end TurmiteInterop.Itinerary
