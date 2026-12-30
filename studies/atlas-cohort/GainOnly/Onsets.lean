import GainOnly.Terminal
import WrapCases.Third
import Short62.Spectrum

/-! Compare sparse snapshots near a proposed entrance. A terminal endpoint
equality suffices even when an earlier segment used a different frame. -/
namespace AtlasFrontier.GainOnly
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways
open TurmiteLean.Highways.Frontier Short62 LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Reached (b : Zone) (f : Replay.Frame) (i : Nat) (a : Snapshot) :=
  walk (ant b) blank i = decode f a

variable {b : Zone} {i p n : Nat} {f : Replay.Frame} {a c : Snapshot}

theorem Reached.at_pose (h : Reached b f i a) :
    (orbit b.word i).cell = a.cell ∧
    PowerTransfer.side (orbit b.word i).heading = a.heading ∧
    (orbit b.word i).read = (decode f a).read := by
  have eq : PowerTransfer.state (orbit b.word i) = decode f a := by
    rw [← Memory.walk_blank,← PowerTransfer.walk_eq]
    exact h
  exact ⟨congrArg TurmiteInterop.State.cell eq,congrArg TurmiteInterop.State.heading eq,
    congrArg TurmiteInterop.State.read eq⟩

theorem Reached.after (h : Reached b f i a) (ok : run f (ant b) n a = some c) :
    Reached b f (i+n) c := by
  have more (k : Nat) : walk (ant b) blank (i+k) = walk (ant b) (decode f a) k := by
    induction k with
    | zero => exact h
    | succ k ih => exact congrArg (TurmiteInterop.step (ant b)) ih
  exact (more n).trans (run_sound ok).destination

/-- Compare consecutive poses using sparse snapshots in a common frame. -/
def paired (b : Zone) (f : Replay.Frame) : Nat → Snapshot → Snapshot → Bool
  | 0, _, _ => true
  | k+1, x, y =>
    decide (y.cell = shift b.drift 1 x.cell ∧ y.heading = x.heading) &&
    match advance f (ant b) x, advance f (ant b) y with
    | some u, some v => paired b f k u v
    | _, _ => false

theorem paired_sound (early : Reached b f i a)
    (later : Reached b f (i+p) c) (ok : paired b f n a c = true) :
    ∀ t, i ≤ t → t < i+n → Aligned b p t ∧ SameHead b p t := by
  induction n generalizing i a c with
  | zero => intro t; omega
  | succ n ih =>
    rw [paired,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro t lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · constructor
      · unfold Aligned
        rw [early.at_pose.1,later.at_pose.1]
        exact ok.1.1
      · have eq := later.at_pose.2.1.trans (ok.1.2.trans early.at_pose.2.1.symm)
        unfold SameHead
        cases h : (orbit b.word (i+p)).heading <;>
          cases h' : (orbit b.word i).heading <;> first | rfl | (rw [h,h'] at eq; contradiction)
    cases ha : advance f (ant b) a with
    | none => simp [ha] at ok
    | some x =>
      cases hc : advance f (ant b) c with
      | none => simp [ha,hc] at ok
      | some y =>
        have u := early.after (n := 1) (c := x) (by simp [SparseReplay.run,ha])
        have v := later.after (n := 1) (c := y) (by simp [SparseReplay.run,hc])
        rw [Nat.add_right_comm i p 1] at v
        exact ih u v (by simpa [ha,hc] using ok.2) t lt (by omega)

def claim : Claim := ⟨band,80669024,80669075,204,1,1,48,8⟩
def point (k : Nat) := (run pad.target (ant band) k late).getD initial

/-- The paired check starts 97 moves into the late tape. Check the two
prior offsets separately to distinguish positions and poses. -/
theorem boundary (hit : Reached band pad.target 80668928 late) :
    Boundary band 204 80669024 80669075 := by
  have atStep (k : Nat) (h : run pad.target (ant band) k late = some (point k)) :=
    (hit.after h).at_pose
  refine ⟨by decide,?_,⟨?_,?_⟩,?_,?_⟩
  · unfold Aligned
    rw [(atStep 95 (by decide +kernel)).1,(atStep 299 (by decide +kernel)).1]
    decide +kernel
  · unfold Aligned
    rw [(atStep 96 (by decide +kernel)).1,(atStep 300 (by decide +kernel)).1]
    decide +kernel
  · intro same
    unfold SameHead at same
    have diff : (point 300).heading ≠ (point 96).heading := by decide +kernel
    apply diff
    rw [← (atStep 300 (by decide +kernel)).2.1,← (atStep 96 (by decide +kernel)).2.1,same]
  · exact paired_sound (p := 204) (n := 50)
      (hit.after (n := 97) (c := point 97) (by decide +kernel))
      (hit.after (n := 301) (c := point 301) (by decide +kernel)) (by decide +kernel)
  · intro same
    have eq : (orbit band.word (80669075-1+204)).read = (orbit band.word (80669075-1)).read :=
      congrArg Reading.symbol same
    rw [(atStep 146 (by decide +kernel)).2.2,(atStep 350 (by decide +kernel)).2.2] at eq
    exact (by decide +kernel : (decode pad.target (point 350)).read ≠
      (decode pad.target (point 146)).read) eq

theorem clocks (endpt : Reached band pad.target 80668928 late) : Proved claim := by
  have hit := from_late endpt
  refine ⟨by decide,by decide,by decide +kernel,alt_sound (by decide +kernel),
    classified hit,boundary endpt,(evidence hit).2.2,?_,?_⟩
  · exact final_interval (schedule hit) (h := 48) (by decide +kernel)
  obtain ⟨f,h⟩ := (wrap hit).exists_windows
  exact ⟨f,fun j hj => h j (Nat.le_of_lt hj),((wrap hit).all f h).2.2.2.2.1⟩
end AtlasFrontier.GainOnly
