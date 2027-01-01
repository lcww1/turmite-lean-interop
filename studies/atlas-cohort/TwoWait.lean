import TwoWait.Rays
import TwoWait.Middle

/-! No single initial wait erases the intersection. In the two windows,
a family of waiting tests does so exactly when it contains 22 and 23.
All results about this walk assume the proposed entrance. -/
namespace AtlasFrontier.LastFailure.TwoWait
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale_ne)
open TurmiteInterop (Interrupted)
set_option autoImplicit false
attribute [local irreducible] orbit

abbrev Common (T i : Nat) (z : Cell) := GapBlank.Shared band.word (T+i) 260 axis.d z
def Survives (T i : Nat) (chosen : Nat → Prop) (z : Cell) :=
  Common T i z ∧ ∀ m, chosen m → GapBlank.Witness band.word (T+i) 260 axis.d m z

variable {T i m : Nat} {z : Cell} (c : Entry T) (h : Window i)
include c h

theorem waits : Waiting (T+i) m ↔ 15 ≤ m := by
  refine ⟨?_,large c.toArrivalWithMarks h⟩
  rintro ⟨pos,no⟩
  by_cases g : m < low i
  · exact (no _ (Nat.le_refl _) (small c.toArrivalWithMarks h pos g)).elim
  by_cases e : m ≤ 14
  · obtain ⟨t,lt,yes⟩ := (near c.toArrivalWithMarks h (by omega) e).1
    exact (no t (by omega) yes).elim
  omega

theorem interrupted (pos : 0 < m) :
    Interrupted (test m) (T+i) ↔ low i ≤ m ∧ m ≤ 14 := by
  constructor
  · rintro ⟨⟨t,lt,yes⟩,bad,_⟩
    refine ⟨Nat.le_of_not_gt (fun g => bad (small c.toArrivalWithMarks h pos g)),?_⟩
    have no : ¬ Waiting (T+i) m := fun w => w.2 t (by omega) yes
    rw [waits c h] at no
    omega
  rintro ⟨a,b⟩
  obtain ⟨before,after⟩ := near c.toArrivalWithMarks h a b
  refine ⟨before,?_,after⟩
  obtain ⟨j,l,r,bad⟩ := (keep c h (z:=left) (.inl rfl) a).mpr (by omega)
  have tr : Translation.Events band.word axis.d 260 (T+i) :=
    fun t ht => (solver c.toArrivalWithMarks).tail.tr t (by omega)
  exact fun ok => (Clash.free (GapBlank.multiple tr m) (Nat.mul_pos (by decide) pos)
    (scale_ne (by decide) pos)).mp ok j left l r bad

theorem shared : Common T i z ↔ z = left ∨ z = right := by
  have lo : 11 ≤ low i ∧ low i ≤ 12 := by unfold low;split <;> decide
  constructor
  · intro shared
    obtain ⟨H,L,e⟩ := sides c.toArrivalWithMarks h
    have bound (m : Nat) (l : low i ≤ m) (u : m ≤ 14) :=
      hit c.toArrivalWithMarks h (m:=m) (by omega) e
        (shared m (by omega) ((interrupted c h (by omega)).mpr ⟨l,u⟩))
    obtain ⟨x,y,z2⟩ := narrow e (bound (low i) (by omega) (by omega))
      (bound (low i+1) (by omega) (by omega))
    obtain ⟨a,b⟩ := z
    dsimp at x y z2
    have eq : b=198 := by omega
    subst b
    have ge : 469 ≤ a := by
      have g := shared 12 (by decide) ((interrupted c h (by decide)).mpr (by omega))
      exact Int.le_of_not_gt (fun v => exclude c h x (by omega) g)
    simp [left,right]
    omega
  intro site m pos bad
  obtain ⟨l,u⟩ := (interrupted c h pos).mp bad
  exact (keep c h site l).mpr (by omega)

/-- The two multipliers are individually necessary and jointly sufficient.
The choice need not be finite and can include every waiting multiplier. -/
theorem removal (chosen : Nat → Prop) (only : ∀ m, chosen m → Waiting (T+i) m) :
    (¬ ∃ z, Survives T i chosen z) ↔ chosen 22 ∧ chosen 23 := by
  have lb : low i ≤ 12 := by unfold low;split <;> decide
  have ne : left ≠ right := by decide
  have bound (m : Nat) (hm : chosen m) : low i ≤ m := by
    have := (waits c h).mp (only m hm)
    omega
  constructor
  · intro no
    constructor
    · apply Classical.byContradiction
      intro missing
      refine no ⟨right,(shared c h).mpr (.inr rfl),fun m hm =>
        (keep c h (.inr rfl) (bound m hm)).mpr ?_⟩
      rintro (⟨e,_⟩|⟨_,rfl⟩)
      · exact ne e.symm
      exact missing hm
    apply Classical.byContradiction
    intro missing
    refine no ⟨left,(shared c h).mpr (.inl rfl),fun m hm =>
      (keep c h (.inl rfl) (bound m hm)).mpr ?_⟩
    rintro (⟨_,rfl⟩|⟨e,_⟩)
    · exact missing hm
    exact ne e
  rintro ⟨a,b⟩ ⟨z,both,still⟩
  have sites := (shared c h).mp both
  rcases sites with l|r
  · exact (keep c h (.inl l) (bound 23 b)).mp (still 23 b) (.inl ⟨l,rfl⟩)
  exact (keep c h (.inr r) (bound 22 a)).mp (still 22 a) (.inr ⟨r,rfl⟩)


omit c h in
theorem exact_in_interval (entry : Entry T) (lo : 5060 ≤ i) (hi : i < 5430) :
    (∃ z, Common T i z) ↔ Window i := by
  constructor
  · intro yes
    by_cases g : Window i
    · exact g
    unfold Window at g
    exact ((middle entry.toArrivalWithMarks (i:=i) (by omega) (by omega)).2.2 yes).elim
  intro good
  exact ⟨left,(shared entry good).mpr (.inl rfl)⟩

omit c h in
instance (j : Nat) : Decidable (Window j) := by unfold Window;infer_instance

omit c h in
theorem count : ((List.range 5430).filter fun j => decide (Window j)).length = 360 ∧
    ∀ j, Window j → j < 5430 := by
  refine ⟨by decide +kernel,?_⟩
  unfold Window;omega

omit c h in
theorem proposed (entry : Entry 86636585) (S : Nat)
    (during : 86641645 ≤ S ∧ S < 86641895 ∨ 86641905 ≤ S ∧ S < 86642015) :
    (∀ m, Waiting S m ↔ 15 ≤ m) ∧
    (∀ m, 0 < m → (Interrupted (test m) S ↔ (if S < 86641895 then 12 else 11) ≤ m ∧ m ≤ 14)) ∧
    (∀ z, GapBlank.Shared band.word S 260 axis.d z ↔ z = left ∨ z = right) ∧
    (∀ chosen : Nat → Prop, (∀ m, chosen m → Waiting S m) →
      ((¬ ∃ z, GapBlank.Shared band.word S 260 axis.d z ∧
        ∀ m, chosen m → GapBlank.Witness band.word S 260 axis.d m z) ↔ chosen 22 ∧ chosen 23)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 86636585 ≤ S by omega)
  have good : Window j := by unfold Window;omega
  rw [show (if 86636585 + j < 86641895 then 12 else 11) = low j by
    unfold low;split <;> split <;> omega]
  exact ⟨fun _ => waits entry good,fun _ => interrupted entry good,fun _ => shared entry good,
    removal entry good⟩

end AtlasFrontier.LastFailure.TwoWait
