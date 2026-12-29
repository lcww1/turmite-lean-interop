import SingleRight.Program
import Corner.Gap

/-! One rectangle at the exact time 24k + 8. Three earlier pairs of
departures distinguish the position, heading and read thresholds. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Op
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem untouched {w : Word} {z : Cell} (T : Nat)
    (h : ∀ j, j < T → z ≠ (orbit w j).cell) : (orbit w T).symbols z = 0 := by
  induction T with
  | zero => rfl
  | succ n ih =>
    simp only [orbit,step,h n (Nat.lt_succ_self n),ite_false,ih (fun j hj => h j (by omega))]

theorem exterior (u : Nat) (z : Cell) (hz : ¬ prefixBox.Inside z) :
    (track (u+3) (entry (u+3))).symbols z = 0 := by
  apply untouched
  exact fun j hj eq => hz (eq.symm ▸ prefix_covers u j hj)

private theorem audit :
    (box.cells.all fun z =>
      if box.Inside (shift delta 1 z) then decide (out.tape (shift delta 1 z) = gate.tape z)
      else decide (gate.tape z = zero)) = true := by decide +kernel

theorem rectangle (u : Nat) : Rectangle (rule (u+3)) (entry (u+3)) (period (u+3)) delta box := by
  have a := enter u
  have b := done u
  have g : gate.pose = ⟨(2,-2),.south⟩ := by decide +kernel
  have o : out.pose = ⟨(0,-4),.south⟩ := by decide +kernel
  unfold track at a b
  refine ⟨by unfold period; omega,by decide,box_covers u,?_,?_,?_,?_,?_⟩
  · rw [a,b]
    simp only [Config.atN,start,g,o]
    decide
  · rw [a,b]
    simp only [Config.atN,start,g,o]
  · intro z hz inside
    have test := List.all_eq_true.mp audit z (box.covers hz)
    simp only [inside,ite_true,decide_eq_true_eq] at test
    rw [a,b]
    simp only [Config.atN,start,test]
  · intro z hz off
    have test := List.all_eq_true.mp audit z (box.covers hz)
    simp only [off,ite_false,decide_eq_true_eq] at test
    rw [a]
    simp only [Config.atN,start,test,val_zero]
  · intro z hz j off
    apply exterior
    simp [Panel.Inside,delta,box,prefixBox,shift] at hz off ⊢
    omega

def view (s : Config) := (s.pose,s.tape s.pose.z)
private theorem view_eq {a : Config} {p : Pose} {x : Aff} (u : Nat) (h : view a = (p,x)) :
    (a.atN u).observe = ⟨p.z,p.h,x.val u⟩ := by
  simp only [view,Prod.mk.injEq] at h
  rw [← h.1,← h.2]
  rfl

/-- The last failure of positional translation. -/
theorem before (u : Nat) :
    (track (u+3) (pathStart (u+3)-1)).cell = (1,-2) ∧
    (track (u+3) (pathStart (u+3)-1+period (u+3))).cell = (-1,-2) := by
  rw [show pathStart (u+3)-1+period (u+3) = entry (u+3)+(49+16*u) by
        unfold pathStart period entry; omega,
      show pathStart (u+3)-1 = 77+24*u by unfold pathStart; omega,
      replay (xs := pre) (by decide +kernel) (by decide +kernel),
      during (xs := nearEnd) (by decide +kernel) (by decide +kernel)]
  simp only [Config.atN,start]
  decide +kernel

/-- North turning right and south turning left meet in the same pose. -/
theorem fork (u : Nat) :
    (track (u+3) (pathStart (u+3))).observe = ⟨(1,-1),.north,u+3⟩ ∧
    (track (u+3) (pathStart (u+3)+period (u+3))).observe = ⟨(-1,-3),.south,u⟩ := by
  rw [show pathStart (u+3)+period (u+3) = entry (u+3)+(50+16*u) by
        unfold pathStart period entry; omega,
      show pathStart (u+3) = 78+24*u by unfold pathStart; omega,
      replay (xs := pre ++ [l]) (by decide +kernel) (by decide +kernel),
      during (xs := nearEnd ++ [l]) (by decide +kernel) (by decide +kernel)]
  rw [view_eq (a := finish init (pre ++ [l])) (p := ⟨(1,-1),.north⟩) (x := K) u
        (by decide +kernel),
      view_eq (a := finish gate (nearEnd ++ [l])) (p := ⟨(-1,-3),.south⟩) (x := ⟨0,1⟩) u
        (by decide +kernel),k_val]
  simp [Aff.val]

theorem join (u : Nat) :
    (track (u+3) (eventStart (u+3))).observe = ⟨(2,-1),.east,u+3⟩ ∧
    (track (u+3) (eventStart (u+3)+period (u+3))).observe = ⟨(0,-3),.east,u+3⟩ ∧
    (track (u+3) (eventStart (u+3))).symbols (1,-1) = 0 ∧
    (track (u+3) (eventStart (u+3)+period (u+3))).symbols (-1,-3) = u+1 := by
  rw [show eventStart (u+3)+period (u+3) = entry (u+3)+(51+16*u) by
        unfold eventStart period entry; omega,
      show eventStart (u+3) = 79+24*u by unfold eventStart; omega,
      replay (xs := pre ++ [l,r]) (by decide +kernel) (by decide +kernel),
      during (xs := nearEnd ++ [l,l]) (by decide +kernel) (by decide +kernel)]
  rw [view_eq (a := finish init (pre ++ [l,r])) (p := ⟨(2,-1),.east⟩) (x := K) u (by decide +kernel),
      view_eq (a := finish gate (nearEnd ++ [l,l])) (p := ⟨(0,-3),.east⟩) (x := K) u
        (by decide +kernel),k_val]
  simp only [Config.atN,start,
    show (finish init (pre ++ [l,r])).tape (1,-1) = zero by decide +kernel,
    show (finish gate (nearEnd ++ [l,l])).tape (-1,-3) = ⟨1,1⟩ by decide +kernel,val_zero]
  simp [Aff.val,Nat.add_comm]

theorem checkpoints (u : Nat) :
    (track (u+3) (entry (u+3))).cell = (2,-2) ∧
    (track (u+3) (entry (u+3)+1)).cell = (1,-2) ∧
    (track (u+3) (entry (u+3)+half (u+3))).cell = (-1,-5) := by
  rw [show half (u+3) = 26+8*u by unfold half; omega,
    during (xs := firstHalf) (by decide +kernel) (by decide +kernel)]
  have h := during (xs := [r]) (a := 1) (t := 0) (by decide +kernel) (by decide +kernel) u
  rw [Nat.zero_mul,Nat.add_zero] at h
  rw [h,enter]
  simp only [Config.atN,start]
  decide +kernel

end AtlasFrontier.SingleRight
