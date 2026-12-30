import GainSixteen.Reverse
import GainOnly.Onsets

/-! The 11 × 10 entrance panel determines the 50 preceding poses.
The reference tape is used only on this panel. The reverse argument assumes
neither a blank-to-reference equality nor the proposed date of arrival. -/
namespace AtlasFrontier.GainSixteen.Ray
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways
open TurmiteLean.Highways.Frontier Short62 LastFailure.LLRRLLR
open GainOnly (point pad)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

abbrev frame := pad.target
abbrev anchor := decode frame (point 97)
abbrev state (t : Nat) := walk (ant band) blank t

theorem reference : LocalReplay.Certificate (ant band) anchor
    (decode frame (point 351)) 254 broad.cells :=
  LocalReplay.source (by decide +kernel :
    LocalReplay.sourceCheck frame (ant band) (point 97) 254 (point 351) broad.cells = true)

theorem in_range : Reverse.Bounded (ant band) anchor broad.cells (0,0) := by
  have ok : (broad.cells.all fun z => decide (anchor.symbols (TurmiteInterop.shift (0,0) z) <
      (ant band).turns.length)) = true := by decide +kernel
  exact fun z mem => of_decide_eq_true (List.all_eq_true.mp ok z mem)

theorem interior : walk (ant band) anchor 50 = decode frame GainOnly.atClock :=
  (run_sound (f := frame) (w := ant band) (a := point 97)
    (n := 50) (b := GainOnly.atClock) (by decide +kernel)).destination

theorem state_orbit (t : Nat) : state t = PowerTransfer.state (orbit band.word t) := by
  rw [← TurmiteLean.Highways.Memory.walk_blank]
  exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank t

theorem join (b k : Nat) : state (b+k) = walk (ant band) (state b) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (TurmiteInterop.step (ant band)) ih

/-- Although the entrance only controls the forward sweep, it forces a
match on the panel fifty moves back. -/
theorem earlier {b : Nat} (hit : Arrival (b+50)) :
    LocalReplay.Match anchor (state b) broad.cells (0,0) := by
  apply Reverse.pullback (w := ant band) (n := 50) (fun j hj => reference.covered j (by omega))
    in_range (fun z _ => valid_walk (valid_blank _) b _)
  rw [interior,← join,state_orbit]
  change band.Entry start (orbit band.word (b+50)) at hit
  refine ⟨?_,?_,?_⟩
  · change (orbit band.word (b+50)).cell = _
    rw [hit.cell,shift_zero]
    decide +kernel
  · change PowerTransfer.side (orbit band.word (b+50)).heading = _
    rw [hit.heading]
    decide +kernel
  · intro z mem
    have inside : broad.Inside z := by
      have ok : (broad.cells.all fun x => decide (broad.Inside x)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp ok z mem)
    have hz : band.Scope z := ⟨z,0,(exact_mask z).mpr inside,by rw [shift_zero]⟩
    have ok : (broad.cells.all fun x => decide
        ((band.expand start).symbols x = (decode frame GainOnly.atClock).symbols x)) = true :=
      by decide +kernel
    have eq := hit.field z hz
    rw [shift_zero] at eq
    change (orbit band.word (b+50)).symbols (TurmiteInterop.shift (0,0) z) = _
    rw [show TurmiteInterop.shift (0,0) z = z by simp [TurmiteInterop.shift]]
    exact eq.trans (of_decide_eq_true (List.all_eq_true.mp ok z mem))

theorem pose {b k : Nat} {a : Snapshot} (hit : Arrival (b+50)) (bound : k < 254)
    (eq : walk (ant band) anchor k = decode frame a) :
    (orbit band.word (b+k)).cell = a.cell ∧
    PowerTransfer.side (orbit band.word (b+k)).heading = a.heading ∧
    (orbit band.word (b+k)).read = (decode frame a).read := by
  have h := reference.observation (earlier hit) bound
  unfold pos dir old at h
  rw [← join,state_orbit,eq] at h
  rw [show TurmiteInterop.shift (0,0) (decode frame a).cell = (decode frame a).cell by
    simp [TurmiteInterop.shift]] at h
  exact h

end AtlasFrontier.GainSixteen.Ray
