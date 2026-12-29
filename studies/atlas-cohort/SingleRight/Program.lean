import SingleRight.Affine
import Corner

/-! Write k = u + 3. The following two programs have a fixed number
of instructions, even though their physical durations grow with k. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Op
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

def K : Aff := ⟨3,1⟩
def init : Config := ⟨⟨(0,0),.north⟩,fun _ => zero⟩
def box : Panel := ⟨-2,-5,5,4⟩
def prefixBox : Panel := ⟨-1,-3,5,5⟩
def delta : Cell := (-2,-2)
def pathStart (k : Nat) := 24*k+6
def eventStart (k : Nat) := 24*k+7
def entry (k : Nat) := 24*k+8
def period (k : Nat) := 16*k+4
def half (k : Nat) := 8*k+2
abbrev track (k : Nat) := orbit (rule k)

/-- Stop three steps short of the first rectangle. -/
def pre : Code :=
  [spin K,r,spin K,r,spin K,r,r,r,r,l,r,spin K,r,spin K,r,
    spin ⟨1,1⟩,l,l,l]
def opening : Code := pre ++ [l,r,r]
def gate := finish init opening

/-- The middle of a period is in a different part of the footprint. -/
def firstHalf : Code :=
  [r,l,r,spin K,r,spin one,r,r,r,l,r,spin ⟨0,1⟩,l]
def nearEnd : Code :=
  firstHalf ++ [l,l,l,spin ⟨2,0⟩,r,spin ⟨2,1⟩,r,spin ⟨0,1⟩,l,l]
def cycle : Code := nearEnd ++ [l,l,r]
def out := finish gate cycle

theorem k_val (u : Nat) : K.val u = u+3 := by simp [K,Aff.val,Nat.add_comm]

theorem empty (u : Nat) : init.atN u = blank := by
  simp [init,Config.atN,start,blank]

theorem replay {xs : Code} {a t : Nat}
    (ok : safe K init xs = true) (time : duration xs = ⟨a,t⟩) (u : Nat) :
    track (u+3) (a+t*u) = (finish init xs).atN u := by
  have h := (sound ok u).1
  rw [k_val,time,empty] at h
  have h0 : runFrom (rule (u+3)) blank (a+t*u) = track (u+3) (a+t*u) := by
    simpa [track,orbit] using run_orbit (rule (u+3)) 0 (a+t*u)
  exact h0.symm.trans h

theorem enter (u : Nat) : track (u+3) (entry (u+3)) = gate.atN u := by
  rw [show entry (u+3) = 80+24*u by unfold entry; omega]
  exact replay (xs := opening) (by decide +kernel) (by decide +kernel) u

theorem during {xs : Code} {a t : Nat}
    (ok : safe K gate xs = true) (time : duration xs = ⟨a,t⟩) (u : Nat) :
    track (u+3) (entry (u+3)+(a+t*u)) = (finish gate xs).atN u := by
  have h := (sound ok u).1
  rw [k_val,time] at h
  unfold track
  rw [← run_orbit,show orbit (rule (u+3)) (entry (u+3)) = gate.atN u from enter u]
  exact h

theorem done (u : Nat) : track (u+3) (entry (u+3)+period (u+3)) = out.atN u := by
  rw [show period (u+3) = 52+16*u by unfold period; omega]
  exact during (xs := cycle) (by decide +kernel) (by decide +kernel) u

theorem counts (u : Nat) (f : Cell → Bool) :
    (sites (u+3) (track (u+3) (entry (u+3))) (period (u+3))).countP f =
      (total f gate cycle).val u := by
  have h := (sound (k := K) (s := gate) (xs := cycle) (by decide +kernel) u).2 f
  rw [k_val,show duration cycle = ⟨52,16⟩ by decide +kernel] at h
  rw [enter,show period (u+3) = 52+16*u by unfold period; omega]
  exact h

private theorem contained {k T m : Nat} {W : Panel}
    (hz : (sites k (track k T) m).countP (fun z => !(decide (W.Inside z))) = 0)
    (j : Nat) (hj : j < m) : W.Inside (track k (T+j)).cell := by
  have mem : (track k (T+j)).cell ∈ sites k (track k T) m :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,by rw [run_orbit]⟩
  simpa using (List.countP_eq_zero.mp hz) _ mem

theorem box_covers (u j : Nat) (hj : j < period (u+3)) :
    box.Inside (track (u+3) (entry (u+3)+j)).cell := by
  refine contained ?_ j hj
  rw [counts,show total (fun z => !(decide (box.Inside z))) gate cycle = zero by decide +kernel,val_zero]

theorem prefix_covers (u j : Nat) (hj : j < entry (u+3)) :
    prefixBox.Inside (track (u+3) j).cell := by
  let f := fun z => !(decide (prefixBox.Inside z))
  have h := (sound (k := K) (s := init) (xs := opening) (by decide +kernel) u).2 f
  rw [k_val,show duration opening = ⟨80,24⟩ by decide +kernel,
    show total f init opening = zero by decide +kernel,val_zero] at h
  have bound : entry (u+3) = 80+24*u := by unfold entry; omega
  change (sites (u+3) (init.atN u) (80+24*u)).countP f = 0 at h
  rw [← bound,empty] at h
  simpa using contained (T := 0) (W := prefixBox) (k := u+3) (m := entry (u+3)) h j hj

end AtlasFrontier.SingleRight
