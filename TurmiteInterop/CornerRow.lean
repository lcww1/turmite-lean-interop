module

public import TurmiteInterop.CornerCertificate

/-! Two adjacent rows of a Pareto frontier. The argument concerns sets
of positions and is independent of the ant, turn rule and clock. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
variable {sx sy : Bool} {P Q : Cell → Prop} {a b m z : Cell}

/-- Points already covered in this order cannot change the frontier. -/
theorem Extreme.covered_iff (sub : ∀ x, P x → Q x)
    (cover : ∀ x, Q x → ∃ y, P y ∧ Beyond sx sy x y) :
    Extreme sx sy Q z ↔ Extreme sx sy P z := by
  constructor
  · rintro ⟨hz,top⟩
    obtain ⟨y,old,above⟩ := cover z hz
    exact ⟨(top y (sub y old) above) ▸ old,fun x hx => top x (sub x hx)⟩
  · rintro ⟨hz,top⟩
    refine ⟨sub _ hz,?_⟩
    intro x hx zx
    obtain ⟨y,old,above⟩ := cover x hx
    exact (show Beyond sx sy x z from
      (top y old (zx.chain above)) ▸ above).unique zx

/-- Oriented coordinates increase towards the interior. Two old extremes
a and b lie one row apart. A point m in the row of a has advanced towards
the column of b. If b and m cover all additions, m replaces a, and b
survives exactly until m reaches that column.

The unchanged case m = a is included. No adjacency assumption on the
columns or bound on the number of intervening landings is needed. -/
theorem Extreme.row_iff (ea : Extreme sx sy P a) (eb : Extreme sx sy P b)
    (rows : orient sy b.2 = orient sy a.2 + 1)
    (left : orient sx b.1 ≤ orient sx m.1) (right : orient sx m.1 ≤ orient sx a.1)
    (level : orient sy m.2 = orient sy a.2)
    (sub : ∀ x, P x → Q x) (seen : Q m)
    (cover : ∀ x, Q x → P x ∨ Beyond sx sy x b ∨ Beyond sx sy x m) :
    Extreme sx sy Q z ↔ z = m ∨
      (Extreme sx sy P z ∧ z ≠ a ∧ (z ≠ b ∨ orient sx b.1 < orient sx m.1)) := by
  have am : Beyond sx sy a m := ⟨right,by omega⟩
  have mb : m ≠ b := by rintro rfl; omega
  have em : Extreme sx sy Q m := by
    refine ⟨seen,?_⟩
    intro x hx mx
    rcases cover x hx with p|xb|xm
    · have eq := ea.2 x p (am.chain mx)
      subst x
      exact am.unique mx
    · have h := (mx.chain xb).2
      omega
    · exact xm.unique mx
  constructor
  · intro ez
    by_cases zm : z = m
    · exact .inl zm
    have za : z ≠ a := by
      rintro rfl
      exact zm (ez.2 _ seen am).symm
    have remain : z ≠ b ∨ orient sx b.1 < orient sx m.1 := by
      by_cases zb : z = b
      · subst z
        right
        apply Classical.byContradiction
        intro no
        exact mb (ez.2 _ seen ⟨by omega,by omega⟩)
      · exact .inl zb
    refine .inr ⟨⟨?_,fun x hx => ez.2 x (sub x hx)⟩,za,remain⟩
    rcases cover z ez.1 with p|zb|zm'
    · exact p
    · exact (ez.2 b (sub b eb.1) zb) ▸ eb.1
    · exact (zm (ez.2 m seen zm').symm).elim
  · rintro (rfl|⟨ez,za,remain⟩)
    · exact em
    refine ⟨sub _ ez.1,?_⟩
    intro x hx zx
    rcases cover x hx with p|xb|xm
    · exact ez.2 x p zx
    · have eq := ez.2 b eb.1 (zx.chain xb)
      exact (show Beyond sx sy x z from eq ▸ xb).unique zx
    · obtain ⟨u,v⟩ := zx.chain xm
      by_cases low : orient sy b.2 ≤ orient sy z.2
      · have eq := ez.2 b eb.1 ⟨Int.le_trans left u,low⟩
        subst z
        rcases remain with no|lt
        · exact (no rfl).elim
        · omega
      · rcases Int.le_total (orient sx z.1) (orient sx a.1) with le|le
        · exact (za (ea.2 z ez.1 ⟨le,by omega⟩)).elim
        · exact (za (ez.2 a ea.1 ⟨le,by omega⟩).symm).elim

end TurmiteInterop.Itinerary.Corner
