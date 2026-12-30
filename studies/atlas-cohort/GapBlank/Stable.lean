import GapReturn.Windows
import Corner.Tail

/-! A single phase comparison, valid at every multiplier and every start.
Compare the entrance colour of z with the eventual colour seen at z + k d
at time T + k p. The latter exists even if z lies outside the path.
The argument uses finite support at the two initial clocks. -/
namespace AtlasFrontier.LastFailure.GapBlank
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale scale_ne)
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local irreducible] orbit

variable {w : Word} {T S p m : Nat} {d z : Cell} {V : Panel}

def phase (w : Word) (T p : Nat) (d z : Cell) (k : Nat) :=
  (orbit w (T+p*k)).symbols (shift d k z)

def Regular (w : Word) (T p : Nat) (d z : Cell) : Prop :=
  ∃ N : Nat, ∀ k, N ≤ k → phase w T p d z k = (orbit w T).symbols z

theorem multiple (tr : Translation.Events w d p T) (m : Nat) :
    Translation.Events w (scale d m) (p*m) T := by
  intro t ht
  exact (repeat_observe tr t ht m).trans (by simp [translate,shift,scale])

theorem scaled (d z : Cell) (m j : Nat) :
    shift (scale d m) j z = shift d (j*m) z := by
  simp [shift,scale,Int.mul_assoc]

theorem consecutive (tr : Translation.Events w d p T) (k : Nat)
    (eq : (orbit w (T+p)).symbols (shift d (k+1) z) =
      (orbit w T).symbols (shift d k z)) :
    phase w T p d z (k+1) = phase w T p d z k := by
  rw [← next_shift] at eq
  unfold phase
  rw [Nat.mul_succ,← Nat.add_assoc,← next_shift]
  exact agreement tr eq _ (by omega)

theorem stable (tr : Translation.Events w d p T) (hd : d ≠ (0,0)) (z : Cell) :
    ∃ N : Nat, ∀ k, N ≤ k → phase w T p d z k = phase w T p d z N := by
  obtain ⟨a,x⟩ := eventually_zero w T hd z
  obtain ⟨b,y⟩ := eventually_zero w (T+p) hd z
  refine ⟨a+b,?_⟩
  intro k hk
  induction hk with
  | refl => rfl
  | @step i hi ih =>
    change a+b ≤ i at hi
    exact (consecutive tr i ((y _ (by omega)).trans (x _ (by omega)).symm)).trans ih

theorem rescale (tr : Translation.Events w d p T) (hd : d ≠ (0,0)) (hm : 0 < m) :
    Regular w T (p*m) (scale d m) z ↔ Regular w T p d z := by
  have mult (k : Nat) :
      phase w T (p*m) (scale d m) z k = phase w T p d z (k*m) := by
    rw [phase,phase,scaled,Nat.mul_assoc,Nat.mul_comm m]
  constructor
  · rintro ⟨a,x⟩
    obtain ⟨b,y⟩ := stable tr hd z
    refine ⟨b,fun k hk => (y k hk).trans ?_⟩
    have large := Nat.le_mul_of_pos_right (a+b) hm
    rw [← y ((a+b)*m) (by omega),← mult,x _ (by omega)]
  rintro ⟨a,x⟩
  refine ⟨a,fun k hk => ?_⟩
  rw [mult,x _ (Nat.le_trans hk (Nat.le_mul_of_pos_right k hm))]

/-- Two individually regular neighbours along the translation direction agree
at the very first comparison. Shift the second test forward using persistence. -/
theorem neighbours (tr : Translation.Events w d p T)
    (here : Regular w T p d z) (next : Regular w T p d (shift d 1 z)) :
    (orbit w (T+p)).symbols (shift d 1 z) = (orbit w T).symbols z := by
  obtain ⟨a,x⟩ := here
  obtain ⟨b,y⟩ := next
  let k := a+b
  have matched : (orbit w (T+p*k)).symbols (shift (scale d k) 1 (shift d 1 z)) =
      (orbit w T).symbols (shift d 1 z) := by
    rw [scaled,Nat.one_mul]
    exact y _ (by unfold k;omega)
  have via := agreement (multiple tr k) matched (T+p) (by omega)
  rw [← via,scaled,Nat.one_mul,add_shift,
    show T+p+p*k=T+p*(k+1) by rw [Nat.mul_succ];omega]
  exact x _ (by unfold k;omega)

theorem regular_rays (tr : Translation.Events w d p T) :
    GapReturn.Agrees w T p d z ↔ ∀ j, Regular w T p d (shift d j z) := by
  constructor
  · intro h j
    refine ⟨0,?_⟩
    intro k _
    induction k with
    | zero => simp [phase]
    | succ k ih =>
      have step := h (k+j)
      rw [show k+j+1=k+1+j by omega,← add_shift,← add_shift d k j] at step
      exact (consecutive tr k step).trans (ih (Nat.zero_le _))
  intro ok j
  rw [← next_shift]
  exact neighbours tr (ok j) (by rw [next_shift]; exact ok _)

/-- All lags use exactly the same field of regular cells. Only the
geometry of the tested sweep changes with the lag. -/
theorem criterion (tr : Translation.Events w d p T) (hp : 0 < p)
    (hd : d ≠ (0,0)) (hm : 0 < m) (lo : T ≤ S) (h : Hull w S (p*m) V) :
    Good w S (p*m) (scale d m) ↔
      ∀ z, Sweep V (scale d m) z → Regular w T p d z := by
  rw [GapReturn.rays (multiple tr m) (Nat.mul_pos hp hm) (scale_ne hd hm) lo h]
  constructor
  · rintro pass z ⟨x,j,hx,rfl⟩
    exact (rescale tr hd hm).mp ((regular_rays (multiple tr m)).mp (pass x hx) j)
  intro ok x hx
  apply (regular_rays (multiple tr m)).mpr
  exact fun j => (rescale tr hd hm).mpr (ok _ ⟨_,j,hx,rfl⟩)

end AtlasFrontier.LastFailure.GapBlank
