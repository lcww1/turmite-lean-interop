import LastFailure.Schedule

/-! Transfer a literal comparison, including both digits and its copy index.
The coordinates here are those of the original lattice. No half-plane,
finite inventory, least-period assumption or direction of motion is needed. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit

/-- Membership in the j-th translate of the tight departure box. A physical
site may occur at more than one index. -/
def InCopy (w : Word) (S q : Nat) (v : Cell) (j : Nat) (z : Cell) : Prop :=
  ∃ B, Hull w S q B ∧ ∃ x, B.Inside x ∧ shift v j x = z

/-- The ordered comparison is at z and z + v in two different states. -/
def Clash (w : Word) (S q : Nat) (v : Cell) (j : Nat) (z : Cell) (l r : Nat) : Prop :=
  InCopy w S q v j z ∧ (orbit w S).symbols z = l ∧
    (orbit w (S+q)).symbols (shift v 1 z) = r ∧ l ≠ r

variable {w : Word} {S q t : Nat} {v z : Cell} {l r : Nat}

/-- Motion of the box is sufficient for membership transfer. -/
theorem InCopy.transfer (tr : Translation.Positions w v q S) (hp : 0 < q)
    (k j : Nat) (z : Cell) :
    InCopy w S q v (k+j) z ↔ InCopy w (S+q*k) q v j z := by
  have step (i : Nat) : (orbit w (S+q*k+i)).cell =
      shift v k (orbit w (S+i)).cell := by
    rw [Nat.add_right_comm]
    exact iterated_drift (f := fun n => (orbit w n).cell) tr _ (by omega) k
  constructor
  · rintro ⟨A,h,x,hx,rfl⟩
    obtain ⟨B,b⟩ := hull_exists w (S+q*k) hp
    refine ⟨B,b,shift v k x,?_,by rw [add_shift,Nat.add_comm k]⟩
    apply h.minimal (fun y => B.Inside (shift v k y)) _ _ _ hx
    · intro a b c d u ha hb hc hd hu
      simp only [Between,Panel.Inside,shift] at *
      omega
    · intro i hi
      rw [← step]
      exact b.cover i hi
  · rintro ⟨B,b,x,hx,rfl⟩
    obtain ⟨A,h⟩ := hull_exists w S hp
    refine ⟨A,h,back v k x,?_,?_⟩
    · apply b.minimal (fun y => A.Inside (back v k y)) _ _ _ hx
      · intro a b c d u ha hb hc hd hu
        simp only [Between,Panel.Inside,back] at *
        omega
      · intro i hi
        rw [step,back_shift]
        exact h.cover i hi
    · rw [Nat.add_comm k,← add_shift,shift_back]

namespace Clash

theorem frozen (tr : Translation.Events w v q S)
    (bad : (orbit w (S+q)).symbols (shift v 1 z) ≠ (orbit w S).symbols z)
    (ht : S ≤ t) :
    (orbit w t).symbols z = (orbit w S).symbols z ∧
    (orbit w (t+q)).symbols (shift v 1 z) = (orbit w (S+q)).symbols (shift v 1 z) := by
  induction ht with
  | refl => exact ⟨rfl,rfl⟩
  | @step i hi ih =>
    have eq : (orbit w (i+q)).cell = shift v 1 (orbit w i).cell :=
      congrArg Reading.cell (tr i hi)
    have ne : z ≠ (orbit w i).cell := by
      intro e
      apply conflict_persists tr bad hi
      rw [e,← eq]
      exact congrArg Reading.symbol (tr i hi)
    have other : shift v 1 z ≠ (orbit w (i+q)).cell := by
      rw [eq]
      simpa [shift,Prod.ext_iff] using ne
    rw [Nat.succ_add,orbit,orbit,step,step]
    simpa only [ne,other,ite_false] using ih

/-- The same pair of sites and the same two digits reappear. Only the
copy number changes when the start advances by whole proposed lags. -/
theorem transfer (tr : Translation.Events w v q S) (hp : 0 < q)
    (k j : Nat) (z : Cell) (l r : Nat) :
    Clash w S q v (k+j) z l r ↔ Clash w (S+q*k) q v j z l r := by
  unfold Clash
  rw [InCopy.transfer (fun t ht => congrArg Reading.cell (tr t ht)) hp k j z]
  by_cases bad : (orbit w (S+q)).symbols (shift v 1 z) = (orbit w S).symbols z
  · rw [agreement tr bad (S+q*k) (by omega),bad]
    constructor <;> rintro ⟨_,a,b,n⟩ <;> exact (n (a.symm.trans b)).elim
  · obtain ⟨a,b⟩ := frozen tr bad (Nat.le_add_right S (q*k))
    rw [a,b]

theorem free (tr : Translation.Events w v q S) (hp : 0 < q) (hd : v ≠ (0,0)) :
    Good w S q v ↔ ∀ j z l r, ¬ Clash w S q v j z l r := by
  constructor
  · rintro ⟨B,b⟩ j z l r ⟨⟨A,h,x,hx,rfl⟩,rfl,rfl,bad⟩
    exact b.excludes_conflict tr (Ne.symm bad) (Nat.le_refl S) x j rfl
      (h.minimal _ (panel_closed B) b.inside x hx)
  intro no
  obtain ⟨B,h⟩ := hull_exists w S hp
  have forward (z) (mem : Sweep B v z) (n : Nat) : Sweep B v (shift v n z) := by
    obtain ⟨x,j,hx,rfl⟩ := mem
    exact ⟨_,n+j,hx,add_shift _ _ _ _⟩
  have pose := tr S (Nat.le_refl _)
  refine ⟨B,of_region hp hd forward
    ⟨congrArg Reading.cell pose,congrArg Reading.heading pose,?_⟩
    (fun x hx => ⟨x,0,hx,by simp⟩) h.cover⟩
  rintro z ⟨x,j,hx,eq⟩
  exact Classical.byContradiction fun bad =>
    no j z _ _ ⟨⟨B,h,x,hx,eq.symm⟩,rfl,rfl,Ne.symm bad⟩

theorem cutoff (tr : Translation.Events w v q S) (hp : 0 < q) (hd : v ≠ (0,0)) (k : Nat) :
    Good w (S+q*k) q v ↔ ∀ i, k ≤ i → ∀ z l r, ¬ Clash w S q v i z l r := by
  rw [free (fun t ht => tr t (by omega)) hp hd]
  constructor
  · intro h i hi z l r
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact fun c => h j z l r ((transfer tr hp k j z l r).mp c)
  · exact fun h j z l r c => h (k+j) (by omega) z l r ((transfer tr hp k j z l r).mpr c)

end Clash
end AtlasFrontier.LastFailure
