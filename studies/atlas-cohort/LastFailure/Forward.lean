import LastFailure.Missing

/-! Reconstruct an entire forward line from one interval and a pair of
digit samples per site. The samples are taken at one fixed successful
comparison. Neither digit of a new pair need match the previous pair. -/
namespace AtlasFrontier.LastFailure.Clash.Span
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {A p q a b l r : Nat} {v d z : Cell}

theorem predict (h : Span w A q v z a b l r) (yes : Good w A q v)
    (tr : Translation.Positions w d p A) (n : Nat) :
    let u := shift d n z
    let x := (orbit w A).symbols u
    let y := (orbit w (A+q)).symbols (shift v 1 u)
    ∀ S, A ≤ S → ∀ j i k, Clash w S q v j u i k ↔
      x ≠ y ∧ a+p*n ≤ S+q*j ∧ S+q*j < b+p*n ∧ i = x ∧ k = y := by
  intro u x y S late j i k
  have obs := yes.choose_spec.readings
  by_cases same : x = y
  · refine iff_of_false ?_ (fun p => p.1 same)
    rintro ⟨_,hx,hy,ne⟩
    exact ne (hx.symm.trans ((agreement obs same.symm S late).symm.trans hy))
  have ha := h.later
  have seen := (h.zero a (by omega)).mpr ⟨Nat.le_refl _,h.nonempty⟩
  have mem := (InCopy.slide (S:=a) (fun t ht => tr t (by omega))
    yes.choose_spec.positive v n 0 z).mp seen.1
  have diff : (orbit w (A+q)).symbols (shift v 1 u) ≠ (orbit w A).symbols u := Ne.symm same
  obtain ⟨hx,hy⟩ := frozen obs diff (show A ≤ a+p*n by omega)
  obtain ⟨c,e,line⟩ := span yes (show A ≤ a+p*n by omega)
    (show Clash w (a+p*n) q v 0 u x y from ⟨mem,hx,hy,same⟩)
  obtain ⟨rfl,rfl⟩ := aligned yes tr n h line
  exact (line.occurs S late j i k).trans (and_iff_right same).symm

end AtlasFrontier.LastFailure.Clash.Span
