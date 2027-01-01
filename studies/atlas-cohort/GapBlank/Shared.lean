import GapBlank.Stable
import LastFailure.Discrepancy

/-!
# When larger multiples keep the same witnesses

If a test passes one lag after the start in question, its witnesses are
exactly the nonregular cells in the original tight departure box.
Consequently the witnesses for two such tests are nested in order of lag.
Their multipliers need not divide one another.
-/
namespace AtlasFrontier.LastFailure.GapBlank
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale scale_ne)
set_option autoImplicit false
attribute [local irreducible] orbit

variable {w : Word} {S p m n : Nat} {d z : Cell}

/-- A physical site on the earlier board. The copy number can depend on the lag. -/
def Witness (w : Word) (S p : Nat) (d : Cell) (m : Nat) (z : Cell) : Prop :=
  ∃ j l r, Clash w S (p*m) (scale d m) j z l r

theorem original (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (next : Good w (S+p) p d) {j l r : Nat} (bad : Clash w S p d j z l r) :
    j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [Nat.add_comm j,Clash.transfer tr hp,Nat.mul_one] at bad
    have later : Translation.Events w d p (S+p) := fun t ht => tr t (by omega)
    exact ((Clash.free later hp hd).mp next j z l r bad).elim

/-- A pass at the next start fixes the rest of the comparison ray.
The first equality alone then decides regularity. -/
theorem inside_regular (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (next : Good w (S+p) p d) (mem : InCopy w S p d 0 z) :
    Regular w S p d z ↔ (orbit w (S+p)).symbols (shift d 1 z) = (orbit w S).symbols z := by
  obtain ⟨B,h,x,hx,e⟩ := mem
  rw [shift_zero] at e
  subst x
  have ahead : InCopy w S p d (1+0) (shift d 1 z) := ⟨B,h,z,hx,rfl⟩
  rw [InCopy.transfer (fun t ht => congrArg Reading.cell (tr t ht)) hp,Nat.mul_one] at ahead
  obtain ⟨C,g,y,hy,f⟩ := ahead
  rw [shift_zero] at f
  subst y
  have rest := (GapReturn.rays tr hp hd (Nat.le_add_right S p) g).mp next _ hy
  constructor
  · intro here
    apply neighbours tr here
    simpa using (regular_rays tr).mp rest 0
  intro eq
  have all : GapReturn.Agrees w S p d z := by
    intro j
    cases j with
    | zero => simpa using eq
    | succ j =>
      have u := rest j
      rw [add_shift,add_shift] at u
      exact u
  simpa using (regular_rays tr).mp all 0

theorem witness_iff (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (hm : 0 < m) (next : Good w (S+p*m) (p*m) (scale d m)) :
    Witness w S p d m z ↔ InCopy w S (p*m) (scale d m) 0 z ∧ ¬ Regular w S p d z := by
  have mt := multiple tr m
  have pm := Nat.mul_pos hp hm
  have dm := scale_ne hd hm
  rw [← rescale (z:=z) tr hd hm]
  constructor
  · rintro ⟨j,l,r,bad⟩
    have zero := original mt pm dm next bad
    subst j
    exact ⟨bad.1,fun eq => bad.2.2.2 (bad.2.1.symm.trans
      (((inside_regular mt pm dm next bad.1).mp eq).symm.trans bad.2.2.1))⟩
  rintro ⟨mem,off⟩
  exact ⟨0,_,_,mem,rfl,rfl,fun eq => off ((inside_regular mt pm dm next mem).mpr eq.symm)⟩

theorem nested (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (hm : 0 < m) (le : m ≤ n)
    (small : Good w (S+p*m) (p*m) (scale d m))
    (large : Good w (S+p*n) (p*n) (scale d n))
    (hit : Witness w S p d m z) : Witness w S p d n z := by
  have hn := Nat.lt_of_lt_of_le hm le
  obtain ⟨⟨B,h,x,hx,e⟩,off⟩ := (witness_iff tr hp hd hm small).mp hit
  rw [shift_zero] at e
  obtain ⟨C,g⟩ := hull_exists w S (Nat.mul_pos hp hn)
  have inside := h.minimal _ (panel_closed C)
    (fun i hi => g.cover i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left p le))) x hx
  exact (witness_iff tr hp hd hn large).mpr ⟨⟨C,g,x,inside,by rw [shift_zero,e]⟩,off⟩

/-- Explain every failed positive multiple at S with the same cell. -/
def Explains (w : Word) (S p : Nat) (d z : Cell) : Prop :=
  ∀ n, 0 < n → ¬ Good w S (p*n) (scale d n) → Witness w S p d n z

/-- Once all tests pass one lag later, checking through any failed
multiplier is sufficient. The conclusion includes all initial waits. -/
theorem reduce (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    (hm : 0 < m) (fails : ¬ Good w S (p*m) (scale d m))
    (later : ∀ n, m ≤ n → Good w (S+p*n) (p*n) (scale d n)) :
    Explains w S p d z ↔ ∀ n, 0 < n → n ≤ m →
      ¬ Good w S (p*n) (scale d n) → Witness w S p d n z := by
  constructor
  · exact fun all n hn _ => all n hn
  intro finite n hn bad
  rcases Nat.le_total n m with le|le
  · exact finite n hn le bad
  exact nested tr hp hd hm le (later _ (Nat.le_refl _)) (later n le)
    (finite m hm (Nat.le_refl _) fails)

/-- A useful test even when the smaller multiplier depends on which
waiting test is considered. All times are physical starting times. -/
theorem extend (tr : Translation.Events w d p S) (hp : 0 < p) (hd : d ≠ (0,0))
    {selected : Nat → Prop}
    (shared : ∀ m, selected m → Witness w S p d m z)
    (cover : ∀ n, 0 < n → ¬ Good w S (p*n) (scale d n) → ¬ selected n →
      Good w (S+p*n) (p*n) (scale d n) ∧
      ∃ m, 0 < m ∧ m ≤ n ∧ selected m ∧ Good w (S+p*m) (p*m) (scale d m)) :
    Explains w S p d z := by
  intro n pos bad
  by_cases sel : selected n
  · exact shared n sel
  obtain ⟨pass,m,hm,le,h,small⟩ := cover n pos bad sel
  exact nested tr hp hd hm le small pass (shared m h)

end AtlasFrontier.LastFailure.GapBlank
