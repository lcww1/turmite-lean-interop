import SingleRight.Onsets
import Corner.Tail

/-! An integral displacement permits a half-period in principle. One
sample on the translating tail rules out that entire congruence class. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] orbit

def advance (n : Nat) : Cell := (-2*(n:Int),-2*(n:Int))
def Allowed (k q : Nat) (v : Cell) : Prop :=
  ∃ n : Nat, q = period k*(n+1) ∧ v = advance (n+1)

theorem multiples (u : Nat) {T q : Nat} {v : Cell} (pos : 0 < q)
    (path : Translation.Positions (rule (u+3)) v q T) : Allowed (u+3) q v := by
  let f := fun t => (track (u+3) t).cell
  let P := period (u+3)
  let E := entry (u+3)
  let H := half (u+3)
  have hp : P = 2 * H := by unfold P period H half; omega
  have base : ∀ t, E ≤ t → f (t+P) = shift delta 1 (f t) :=
    (positions_iff u E).mpr (by unfold pathStart E entry; omega)
  have a := iterated_drift (f := f) path (T+E) (by omega) P
  have b := iterated_drift base (T+E) (by omega) q
  rw [Nat.mul_comm q] at a
  have speed := a.symm.trans b
  simp [shift,delta,hp,Int.mul_assoc] at speed
  have he : (0:Int) < H := by unfold H half; omega
  have x : (H:Int) * v.1 = -(q:Int) := by omega
  have y : v.1 = v.2 := Int.eq_of_mul_eq_mul_left (by omega : (H:Int) ≠ 0) (by omega)
  have neg : v.1 < 0 := by
    by_cases h : 0 ≤ v.1
    · have := Int.mul_nonneg (Int.le_of_lt he) h
      omega
    omega
  let m := (-v.1).toNat
  have hv : (m:Int) = -v.1 := Int.toNat_of_nonneg (by omega)
  have hq : q = H*m := by
    rw [← Int.ofNat_inj,Int.natCast_mul,hv,Int.mul_neg,x,Int.neg_neg]
  have eo : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  rcases eo with even | odd
  · refine ⟨m/2-1,?_,Prod.ext (by simp [advance]; omega) (by simp [advance]; omega)⟩
    change q = P * _
    rw [show m/2-1+1 = m/2 by omega,hp,Nat.mul_comm 2 H,Nat.mul_assoc,← even,hq]
  · rw [odd,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm H 2,← hp] at hq
    have eq := translation_on_tail (f := f) (by omega : 0 < P) base path E (Nat.le_refl _)
    rw [hq,Nat.add_comm (P*_ ),← Nat.add_assoc,iterated_drift base _ (by omega)] at eq
    have start : f E = (2,-2) := (checkpoints u).1
    have mid : f (E+H) = (-1,-5) := (checkpoints u).2.2
    rw [start,mid] at eq
    simp [shift,delta] at eq
    omega

theorem position_lags (u T q : Nat) (v : Cell) (pos : 0 < q) :
    Translation.Positions (rule (u+3)) v q T ↔ pathStart (u+3) ≤ T ∧ Allowed (u+3) q v := by
  constructor
  · intro h
    exact ⟨(any_position_iff (rectangle u).positive (positions_iff u) T).mp ⟨q,v,pos,h⟩,
      multiples u pos h⟩
  · rintro ⟨lo,n,rfl,rfl⟩ t ht
    have e := iterated_drift (f := fun i => (track (u+3) i).cell)
      ((positions_iff u T).mpr lo) t ht (n+1)
    exact e.trans (by simp [shift,delta,advance,Int.mul_comm])

theorem pose_lags (u T q : Nat) (v : Cell) (pos : 0 < q) :
    Translation.Poses (rule (u+3)) v q T ↔ eventStart (u+3) ≤ T ∧ Allowed (u+3) q v := by
  constructor
  · intro h
    exact ⟨(any_pose_iff (rectangle u).positive (poses_iff u) T).mp ⟨q,v,pos,h⟩,
      multiples u pos (T := T) (fun t ht => (h t ht).1)⟩
  · rintro ⟨lo,h⟩ t ht
    refine ⟨(position_lags u T q v pos).mpr ⟨by unfold pathStart eventStart at *; omega,h⟩ t ht,?_⟩
    obtain ⟨n,rfl,_⟩ := h
    exact repeat_eq (T := T) (f := fun i => (track (u+3) i).heading)
      (fun i hi => ((poses_iff u T).mpr lo i hi).2) t ht (n+1)

theorem turn_lags (u T q : Nat) (pos : 0 < q) :
    (∀ t, T ≤ t → relativeTurn (rule (u+3)) (t+q) = relativeTurn (rule (u+3)) t) ↔
      eventStart (u+3) ≤ T ∧ period (u+3) ∣ q := by
  constructor
  · intro h
    obtain ⟨v,eq⟩ := (TurnGeometry.turns_iff_pose (w := rule (u+3)) (d := delta)
      (by decide) ((positions_iff u _).mpr (Nat.le_refl _)) (T := T) (q := q)).mp h
    obtain ⟨lo,n,rfl,_⟩ := (pose_lags u T q v pos).mp eq
    exact ⟨lo,n+1,rfl⟩
  · rintro ⟨lo,n,rfl⟩ t ht
    exact repeat_eq ((turns_iff u T).mpr lo) t ht n

theorem event_lags (u T q : Nat) (v : Cell) (pos : 0 < q) :
    Translation.Events (rule (u+3)) v q T ↔ eventStart (u+3) ≤ T ∧ Allowed (u+3) q v := by
  constructor
  · intro h
    have path : Translation.Positions (rule (u+3)) v q T :=
      fun t ht => congrArg Reading.cell (h t ht)
    exact ⟨(any_event_iff (rectangle u).positive (events_iff u) T).mp ⟨q,v,pos,h⟩,
      multiples u pos path⟩
  · rintro ⟨lo,n,rfl,rfl⟩ t ht
    exact (repeat_observe ((events_iff u T).mpr lo) t ht (n+1)).trans
      (by simp [translate,shift,advance,delta,Int.mul_comm])

end AtlasFrontier.SingleRight
