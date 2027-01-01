import GapBlank.Shared

/-!
# A failure witnessed for every positive multiple

The last disagreement on any offending ray works at every multiple,
including infinitely many multipliers still waiting to pass.
-/
namespace AtlasFrontier.LastFailure.GapBlank
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale scale_ne)
set_option autoImplicit false
attribute [local irreducible] orbit

variable {w : Word} {S p n j : Nat} {d z : Cell}

/-- Group the copies in blocks of n. The old copy belongs to block j/n. -/
theorem regroup (tr : Translation.Events w d p S) (hp : 0 < p) (hn : 0 < n)
    (mem : InCopy w S p d j z) : InCopy w S (p*n) (scale d n) (j/n) z := by
  have pos := Nat.mul_pos hp hn
  have old : InCopy w (S+p*j) p d 0 z := by
    rw [← InCopy.transfer (fun t ht => congrArg Reading.cell (tr t ht)) hp,Nat.add_zero]
    exact mem
  rw [show j/n = j/n + 0 by omega,
    InCopy.transfer (fun t ht => congrArg Reading.cell (multiple tr n t ht)) pos]
  obtain ⟨A,a,x,hx,e⟩ := old
  rw [shift_zero] at e
  obtain ⟨B,b⟩ := hull_exists w (S+p*n*(j/n)) pos
  refine ⟨B,b,x,a.minimal _ (panel_closed B) ?_ _ hx,by rw [shift_zero,e]⟩
  intro i hi
  have eq : S+p*j+i = S+p*n*(j/n)+(p*(j%n)+i) := by
    have v := congrArg (p * ·) (Nat.mod_add_div j n)
    rw [Nat.mul_add,← Nat.mul_assoc] at v
    omega
  rw [eq]
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt j hn))
  rw [Nat.mul_succ] at bound
  exact b.cover _ (by omega)

/-- Only the comparisons strictly ahead of z on the same ray have to agree. -/
theorem terminal (tr : Translation.Events w d p S) (hp : 0 < p)
    {l r : Nat} (hit : Clash w S p d j z l r)
    (clear : ∀ k : Nat, 0 < k → (orbit w (S+p)).symbols (shift d (k+1) z) =
      (orbit w S).symbols (shift d k z)) (hn : 0 < n) :
    Clash w S (p*n) (scale d n) (j/n) z l r := by
  refine ⟨regroup tr hp hn hit.1,hit.2.1,?_,hit.2.2.2⟩
  rw [scaled,Nat.one_mul]
  change phase w S p d z n = r
  induction hn with
  | refl => simpa [phase] using hit.2.2.1
  | @step k hk ih => exact (consecutive tr k (clear k hk)).trans ih

private theorem last (P : Nat → Prop) (bad : ∃ j, P j) (N : Nat)
    (finite : ∀ k, N ≤ k → ¬ P k) : ∃ j, P j ∧ ∀ k, j < k → ¬ P k := by
  induction N with
  | zero =>
    obtain ⟨j,h⟩ := bad
    exact (finite j (by omega) h).elim
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n,h,finite⟩
    exact ih fun k hk => if e : k=n then e.symm ▸ h else finite k (by omega)

/-- Under exact event translation, failure at the base lag is equivalent
to one *physical* site witnessing failure at every multiple. -/
theorem universal_iff (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0)) :
    (∃ z, ∀ n : Nat, 0 < n → Witness w S p d n z) ↔ ¬ Good w S p d := by
  constructor
  · rintro ⟨z,all⟩ pass
    obtain ⟨j,l,r,h⟩ := all 1 (by decide)
    rw [Nat.mul_one,show scale d 1 = d by simp [scale]] at h
    exact (Clash.free tr hp hd).mp pass j z l r h
  intro fails
  obtain ⟨A,h⟩ := hull_exists w S hp
  have bad := mt (GapReturn.rays tr hp hd (Nat.le_refl S) h).mpr fails
  simp only [GapReturn.Agrees,Classical.not_forall] at bad
  obtain ⟨x,hx,one⟩ := bad
  obtain ⟨a,left⟩ := eventually_zero w S hd x
  obtain ⟨b,right⟩ := eventually_zero w (S+p) hd x
  obtain ⟨k,ne,after⟩ := last _ one (a+b)
    (fun i hi neq => neq ((right _ (by omega)).trans (left _ (by omega)).symm))
  have hit : Clash w S p d k (shift d k x) _ _ :=
    ⟨⟨A,h,x,hx,rfl⟩,rfl,rfl,fun eq => ne (by rw [← next_shift];exact eq.symm)⟩
  refine ⟨shift d k x,fun n hn => ⟨_,_,_,terminal tr hp hit ?_ hn⟩⟩
  intro i hi
  rw [add_shift,add_shift,show i+1+k=i+k+1 by omega]
  exact Classical.byContradiction (after _ (by omega))

end AtlasFrontier.LastFailure.GapBlank
