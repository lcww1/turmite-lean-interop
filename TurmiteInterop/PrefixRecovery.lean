module

public import TurmiteInterop.SingleSite

/-! An n-step consequence of Merlin's last-departure argument.
   Future agreement determines the erased observation prefix exactly when
   every address in that prefix is read again at or beyond the cut. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.SingleSite
universe u v w
variable {H : Type u} {X : Type v} {A : Type w}
variable {m : Rule H X A} {c d : Config H X A} {i n : Nat}

/-- Only the observations are recovered. The full tape may remain unknown. -/
def Recovers (m : Rule H X A) (c : Config H X A) (n : Nat) : Prop :=
  ∀ d, Same m (run m c n) (run m d n) → Same m c d

/-- Every prefix address is visited at or beyond the cut. -/
def Covered (m : Rule H X A) (c : Config H X A) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ j, n ≤ j ∧ m.site (run m c j).head = m.site (run m c i).head

private theorem same_later (h : Same m (run m c i) (run m d i)) (le : i ≤ n) :
    Same m (run m c n) (run m d n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  intro j
  rw [← run_add,← run_add, Nat.add_assoc,run_add m c i,run_add m d i]
  exact h (k+j)

private theorem merge_back (inj : Function.Injective (step m))
    (later : Same m (step m c) (step m d)) (again : ¬ Last m c) : Same m c d := by
  intro j
  cases j with
  | zero =>
    change obs m c = obs m d
    exact Classical.byContradiction fun ne => again (last_of_merge inj later ne).2.2
  | succ j =>
    rw [Nat.add_comm,run_add,run_add m d]
    exact later j

/-- Sufficiency uses injectivity alone. -/
theorem recover_covered (inj : Function.Injective (step m))
    (cover : Covered m c n) : Recovers m c n := by
  induction n with
  | zero => exact fun d h => h
  | succ n ih =>
    intro d same
    have prev : Covered m c n := by
      intro i hi
      obtain ⟨j,hj,e⟩ := cover i (by omega)
      exact ⟨j,by omega,e⟩
    apply ih prev d
    apply merge_back inj same
    intro last
    obtain ⟨j,hj,eq⟩ := cover n (by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [run_add m c (n+1)] at eq
    exact last k eq

/-- Follow later visits until the finite prefix is exhausted. -/
theorem covered_of_no_last (hn : ∀ i, i < n → ¬ Last m (run m c i)) :
    Covered m c n := by
  intro i hi
  suffices aux : ∀ a i : Nat, n-i = a → i < n → ∃ j, n ≤ j ∧
      m.site (run m c j).head = m.site (run m c i).head from aux _ i rfl hi
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro i ha lt
    have found : ∃ k, m.site (run m (step m (run m c i)) k).head =
        m.site (run m c i).head := by
      exact Classical.byContradiction fun no => hn i lt (fun k e => no ⟨k,e⟩)
    obtain ⟨k,e⟩ := found
    change m.site (run m (run m c (i+1)) k).head = _ at e
    rw [← run_add] at e
    by_cases h : n ≤ i+1+k
    · exact ⟨_,h,e⟩
    · obtain ⟨j,hj,eq⟩ := ih (n-(i+1+k)) (by omega) (i+1+k) rfl (by omega)
      exact ⟨j,hj,eq.trans e⟩

/-- Restrict competing starts to a class of tapes. Their heads remain free. -/
def RecoversIn (m : Rule H X A) (P : (X → A) → Prop) (c : Config H X A) (n : Nat) : Prop :=
  ∀ d, P d.tape → Same m (run m c n) (run m d n) → Same m c d

/-- Recovery for a class stable under edits, including finite changes to any background. -/
theorem prefix_recovery_in {P : (X → A) → Prop}
    (inj : Function.Injective (step m)) (onto : Function.Surjective (step m))
    (two : ∀ a : A, ∃ b, b ≠ a) (closed : Stable P) (ok : P c.tape) :
    RecoversIn m P c n ↔ Covered m c n := by
  refine ⟨fun recover => covered_of_no_last ?_,fun h d _ => recover_covered inj h d⟩
  intro i hi last
  have valid (t : Nat) : P (run m c t).tape := by
    induction t with
    | zero => exact ok
    | succ t ih => exact closed _ ih _ _
  obtain ⟨d,hd,ne,same⟩ := (alternative_iff (c := run m c i) inj onto closed (valid i) i).mpr
    ⟨last,two _⟩
  have h : Same m (run m c (i+1)) (run m d (i+1)) := same
  exact ne (recover d hd (same_later h hi) i).symm

/-- The full future determines the observation prefix exactly when it revisits
every address in that prefix. No finiteness or periodicity is assumed. -/
theorem prefix_recovery (inj : Function.Injective (step m))
    (onto : Function.Surjective (step m)) (two : ∀ a : A, ∃ b, b ≠ a) :
    Recovers m c n ↔ Covered m c n := by
  have closed : Stable (fun _ : X → A => True) := fun _ _ _ _ => trivial
  simpa only [RecoversIn,Recovers,true_implies] using
    (prefix_recovery_in (c := c) (n := n) inj onto two closed trivial)

end TurmiteInterop.SingleSite
