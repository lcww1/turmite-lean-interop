import Short62.Diagnostics

/-! If the previous departure is outside the first hull it cannot
obstruct a later copy of that hull either. In a delayed case this gives
a distinct witness to failure, even without supplying an inventory. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit

private theorem between_shift {a b u x : Int} {k : Nat}
    (base : a ≤ x ∧ x < b)
    (tip : a ≤ x+k*u+u ∧ x+k*u+u < b) :
    a ≤ x+k*u ∧ x+k*u < b := by
  by_cases hu : 0 ≤ u
  · have := Int.mul_nonneg (Int.natCast_nonneg k) hu
    omega
  have := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ -u by omega)
  rw [Int.mul_neg] at this
  omega

theorem sweep_behind {U : Panel} {d z : Cell}
    (inside : U.Inside (shift d 1 z)) (hit : Sweep U d z) : U.Inside z := by
  obtain ⟨x,k,h,rfl⟩ := hit
  simp only [Panel.Inside,shift,Int.natCast_one,Int.one_mul] at h inside ⊢
  have a := between_shift ⟨h.1,h.2.1⟩ ⟨inside.1,inside.2.1⟩
  exact ⟨a.1,a.2,between_shift h.2.2 inside.2.2⟩

theorem another {w : Word} {T p : Nat} {U : Panel} {d z : Cell}
    (hp : 0 < p) (hd : d ≠ (0,0)) (tr : Translation.Events w d p T)
    (u : Hull w T p U) (inside : U.Inside (shift d 1 z)) (off : ¬ U.Inside z)
    (fail : ¬ Good w T p d) :
    ∃ y, y ≠ z ∧ Sweep U d y ∧
      (orbit w (T+p)).symbols (shift d 1 y) ≠ (orbit w T).symbols y := by
  apply Classical.byContradiction
  intro none
  apply fail
  have pose := tr _ (Nat.le_refl _)
  refine ⟨U,of_region (R := Sweep U d) hp hd ?_
    ⟨congrArg Reading.cell pose,congrArg Reading.heading pose,?_⟩
    (fun x hx => ⟨x,0,hx,by simp⟩) u.cover⟩
  · rintro y ⟨x,k,hx,rfl⟩ n
    exact ⟨x,n+k,hx,add_shift _ _ _ _⟩
  intro y hy
  have ne : y ≠ z := fun e => off (sweep_behind inside (e ▸ hy))
  exact Classical.byContradiction (fun bad => none ⟨y,ne,hy,bad⟩)

end AtlasFrontier.LastFailure

namespace AtlasFrontier.Short62.Record
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle LastFailure
set_option autoImplicit false
attribute [local irreducible] orbit

theorem prior_conflict (r : Record) :
    (orbit r.c.word (r.c.obs+r.c.lag)).symbols (shift r.c.drift 1 r.prev) ≠
      (orbit r.c.word r.c.obs).symbols r.prev := by
  have earlier := r.proof.boundary.ordered
  have clock : r.c.obs-1+1 = r.c.obs := by omega
  have tr : Translation.Events r.c.word r.c.drift r.c.lag (r.c.obs-1+1) :=
    by rw [clock]; exact r.proof.events
  have first : ¬ Translation.Events r.c.word r.c.drift r.c.lag (r.c.obs-1) :=
    fun y => (Nat.not_le_of_lt (by omega : r.c.obs-1 < r.c.obs))
      (((r.proof.boundary.onsets r.proof.events).2.2 _).mp y)
  simpa only [r.previous,clock] using predecessor_conflict tr first

theorem other_conflict (r : Record) (off : r.contains = false) (late : 0 < r.c.delay) :
    ∃ y, y ≠ r.prev ∧ Sweep r.box r.c.drift y ∧
      (orbit r.c.word (r.c.obs+r.c.lag)).symbols (shift r.c.drift 1 y) ≠
      (orbit r.c.word r.c.obs).symbols y := by
  apply another r.proof.positive r.proof.moves r.proof.events r.tight
  · have earlier := r.proof.boundary.ordered
    have hp := r.proof.positive
    have tr : Translation.Events r.c.word r.c.drift r.c.lag (r.c.obs-1+1) :=
      by rw [show r.c.obs-1+1=r.c.obs by omega];exact r.proof.events
    have hit := r.tight.cover (r.c.lag-1) (by omega)
    rw [show r.c.obs+(r.c.lag-1)=r.c.obs-1+r.c.lag by omega,predecessor_position tr,r.previous] at hit
    exact hit
  · exact of_decide_eq_false off
  rw [r.proof.rectangle,Claim.atBox]
  omega

end AtlasFrontier.Short62.Record
