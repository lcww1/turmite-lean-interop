import GapReturn.Windows
import FinalR.Clock

/-! The exact additional field test outside a supplied local entrance.
The old sweep need not come from a successful rectangle. Its known
one-step conflicts must have been left behind by the target box. -/
namespace AtlasFrontier.LastFailure.GapReturn
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale scale_ne)
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {w : Word} {T S p m : Nat} {d : Cell} {B V : Panel}

/-- Every later departure is in the original forward sweep. -/
theorem covered (tr : Translation.Events w d p T) (hp : 0 < p)
    (inside : ∀ i, i < p → B.Inside (orbit w (T+i)).cell) (t : Nat) (lo : T ≤ t) :
    Sweep B d (orbit w t).cell := by
  let i := (t-T)%p
  let k := (t-T)/p
  have time : t = T+i+p*k := by
    have := Nat.mod_add_div (t-T) p
    unfold i k; omega
  exact ⟨_,k,inside i (Nat.mod_lt _ hp),(congrArg (fun j => (orbit w j).cell) time).trans
    (congrArg Reading.cell (repeat_observe tr _ (by omega) _))⟩

/-- Assume a forward-closed region R containing the whole target box.
Within R, no ray enters the original sweep from outside, and the known
one-period comparison agrees throughout the original sweep. For any
positive lag multiple the precise exterior test is then blankness on
the set difference of the two sweeps. -/
theorem exterior (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (inside : ∀ i, i < p → B.Inside (orbit w (T+i)).cell)
    (hm : 0 < m) (lo : T ≤ S) (h : Hull w S (p*m) V)
    (R : Cell → Prop) (fwd : ∀ z, R z → ∀ k, R (shift d k z))
    (backward : ∀ z, R z → B.Inside (shift d 1 z) → B.Inside z)
    (agree : ∀ z, R z → Sweep B d z →
      (orbit w (T+p)).symbols (shift d 1 z) = (orbit w T).symbols z)
    (late : ∀ z, V.Inside z → R z) :
    Good w S (p*m) (scale d m) ↔
      ∀ z, Sweep V (scale d m) z → ¬ Sweep B d z → (orbit w T).symbols z = 0 := by
  have multiple : Translation.Events w (scale d m) (p*m) T := by
    intro t ht
    exact (repeat_observe tr t ht m).trans (by simp [translate,shift,scale])
  rw [rays multiple (Nat.mul_pos hp hm) (scale_ne hd hm) lo h]
  have next (z : Cell) (mem : Sweep B d z) (k : Nat) : Sweep B d (shift d k z) := by
    obtain ⟨x,j,hx,rfl⟩ := mem
    exact ⟨_,k+j,hx,add_shift _ _ _ _⟩
  have mul (z : Cell) (j : Nat) : shift (scale d m) j z = shift d (j*m) z := by
    simp [shift,scale,Int.mul_assoc]
  have away (z : Cell) (loc : R z) (miss : ¬ Sweep B d z) (k : Nat) :
      ¬ Sweep B d (shift d k z) := by
    induction k with
    | zero => simpa using miss
    | succ k ih =>
      rw [← next_shift]
      rintro ⟨x,(_|j),hx,eq⟩
      · rw [shift_zero] at eq
        exact ih ⟨_,0,backward _ (fwd z loc k) (by rw [eq];exact hx),by simp⟩
      · rw [← next_shift d j x] at eq
        exact ih ⟨x,j,hx,by simpa [shift,Prod.ext_iff] using eq⟩
  have clear (z : Cell) (hz : V.Inside z) (miss : ¬ Sweep B d z) :
      Agrees w T (p*m) (scale d m) z ↔ Clear w T (scale d m) z := by
    apply clear_iff (scale_ne hd hm)
    intro i _ j eq
    have mem := covered tr hp inside (T+i) (by omega)
    rw [eq,mul] at mem
    exact away z (late z hz) miss _ mem
  constructor
  · rintro ok _ ⟨x,j,hx,rfl⟩ off
    exact (clear x hx (fun mem => off (by rw [mul];exact next _ mem _))).mp (ok x hx) j
  intro blank z hz
  by_cases mem : Sweep B d z
  · have power (x : Cell) (loc : R x) (here : Sweep B d x) (k : Nat) :
        (orbit w (T+p*k)).symbols (shift d k x) = (orbit w T).symbols x := by
      induction k with
      | zero => simp
      | succ k ih =>
        have once := agreement tr (agree _ (fwd x loc k) (next x here k)) (T+p*k) (by omega)
        rw [Nat.mul_succ,← Nat.add_assoc,← next_shift,once,ih]
    intro j
    rw [mul,mul,Nat.succ_mul,Nat.add_comm (j*m),← add_shift]
    exact power _ (fwd _ (late z hz) _) (next _ mem _) _
  · exact (clear z hz mem).mpr fun j =>
      blank _ ⟨_,j,hz,rfl⟩ (by rw [mul];exact away z (late z hz) mem _)

end AtlasFrontier.LastFailure.GapReturn
