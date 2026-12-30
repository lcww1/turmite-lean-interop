import LastFailure.Lines

/-! A sufficiently long site interval forces regularly spaced agreements
on the same drift line. This uses the successes at whole test lags. -/
namespace AtlasFrontier.LastFailure.Clash.Span
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {A p q m a b l r : Nat} {v d z : Cell}

/-- A translated loss window covering a known success forces agreement
at the translated site. The agreement persists even while the site
lies outside the tested sweep. -/
theorem forced (h : Span w A q v z a b l r) (yes : Good w A q v)
    (tr : Translation.Positions w d p A)
    (t n c : Nat) (ht : a ≤ t) (lt : t < b) (eq : t+p*n = A+q*c)
    (S : Nat) (late : A ≤ S) :
    (orbit w (S+q)).symbols (shift v 1 (shift d n z)) = (orbit w S).symbols (shift d n z) := by
  have ha := h.later
  have mem := (h.zero t (by omega)).mpr ⟨ht,lt⟩
  have reach := (InCopy.slide (S:=t) (fun s hs => tr s (by omega))
    yes.choose_spec.positive v n 0 z).mp mem.1
  rw [eq] at reach
  have obs := yes.choose_spec.readings
  have start : (orbit w (A+q)).symbols (shift v 1 (shift d n z)) =
      (orbit w A).symbols (shift d n z) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,u'⟩ := frozen obs bad (Nat.le_add_right A (q*c))
    exact (free obs yes.choose_spec.positive yes.choose_spec.moves).mp yes _ _ _ _
      ((transfer obs yes.choose_spec.positive c 0 _ _ _).mpr ⟨reach,u,u',Ne.symm bad⟩)
  exact agreement obs start S late

/-- All occupied residue classes have to fit inside one open lag.
The upper endpoint may equal the next success because it is excluded. -/
theorem fits (h : Span w A q v z a b l r) (yes : Good w A q v) :
    0 < (a-A)%q ∧ (a-A)%q + (b-a) ≤ q := by
  have ha := h.later
  have hb := h.nonempty
  have positive := yes.choose_spec.positive
  have no (t c : Nat) (eq : t = A+q*c) (ht : a ≤ t) (lt : t < b) : False := by
    have bad := (h.zero t (by omega)).mpr ⟨ht,lt⟩
    rw [eq] at bad
    have obs := yes.choose_spec.readings
    exact (free obs positive yes.choose_spec.moves).mp yes _ _ _ _
      ((transfer obs positive c 0 z l r).mpr bad)
  have dec := Nat.mod_add_div (a-A) q
  have bound := Nat.mod_lt (a-A) positive
  constructor
  · apply Classical.byContradiction
    intro e
    exact no a ((a-A)/q) (by omega) (by omega) hb
  · apply Classical.byContradiction
    intro e
    apply no _ ((a-A)/q+1) rfl <;> rw [Nat.mul_succ] <;> omega

/-- If an interval in the original rectangle lasts at least one positional
period, one residue class of forward translates is absent. Here q = p*m.
Every site in that class agrees at every later start, not only on the
successful residue. -/
theorem missing (h : Span w A (p*m) v z a b l r) (yes : Good w A (p*m) v)
    (tr : Translation.Positions w d p A) (wide : a+p ≤ b) :
    ∃ n, 0 < n ∧ n < m ∧ ∀ k S, A ≤ S →
      (orbit w (S+p*m)).symbols (shift v 1 (shift d (n+m*k) z)) =
      (orbit w S).symbols (shift d (n+m*k) z) := by
  let q := p*m
  have positive : 0 < q := yes.choose_spec.positive
  have hp : 0 < p := Nat.pos_of_mul_pos_right positive
  let c := (a-A)/q
  let u := (a-A)%q
  have hu : u < q := Nat.mod_lt _ positive
  have ha := h.later
  have hb := h.nonempty
  have dec : a = A+u+q*c := by
    have := Nat.mod_add_div (a-A) q
    unfold u c
    omega
  have pos : 0 < u := (h.fits yes).1
  have bound : u+(b-a) ≤ q := (h.fits yes).2
  let n := (q-u)/p
  let e := (q-u)%p
  have part : e+p*n = q-u := Nat.mod_add_div (q-u) p
  have small : e < p := Nat.mod_lt _ hp
  have hit : a+e+p*n = A+q*(c+1) := by rw [Nat.mul_succ]; omega
  have one : 0 < n := by
    by_cases zero : n = 0
    · rw [zero,Nat.mul_zero] at part
      omega
    exact Nat.pos_of_ne_zero zero
  have size : n < m := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; change q-u < q; omega)
  refine ⟨n,one,size,?_⟩
  intro k S late
  apply h.forced yes tr (a+e) (n+m*k) (c+1+k) (by omega) (by omega) _ S late
  rw [Nat.mul_add p n,← Nat.mul_assoc p m,Nat.mul_add (p*m),← Nat.add_assoc,hit]
  unfold q
  omega

end AtlasFrontier.LastFailure.Clash.Span
