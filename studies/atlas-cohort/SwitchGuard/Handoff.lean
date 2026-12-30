import SwitchGuard.ApproachData
import TurmiteInterop.GuardedTransfer
import Opposite.Approach

/-! A partial state at the cut is enough to replay the suffix. We first
state that requirement independently of the machine used to reach it. -/
namespace AtlasFrontier.SwitchGuard
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LastFailure.Switch
open TurmiteLean.Highways (orbit)
open Approach (keep mask at61587456 at62357120)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000
set_option Elab.async false
attribute [local irreducible] orbit

abbrev Late := Guarded keep grid word at61587456 at62357120 769664

/-- Only cells on the allowed tiles are compared. The other
nonzero tiles in the numerical input have deliberately been omitted. -/
def Input (s : State) := Agree (region keep grid) (decode grid at61587456) s

def keys := (List.range (71*76)).filter mask.testBit

theorem count : keys.length = 1090 := by decide +kernel

theorem coverage (z : Cell) (h : region keep grid z) : tile grid z ∈ keys := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,(Bool.and_eq_true_iff.mp h.2).2⟩
  have inside := h.1
  simp only [grid,Replay.Frame.Inside,tile] at *
  omega

/-- An executable partial comparison at a standard checkpoint. -/
def check (a : Snapshot) :=
  decide (at61587456.cell = a.cell ∧ at61587456.heading = a.heading) &&
    keys.all fun k => decide (at61587456.board.lookup k = a.board.lookup k)

theorem matches_at {a : Snapshot} (ok : check a = true) : Input (decode grid a) :=
  agree_tiles keys coverage (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
    (Bool.and_eq_true_iff.mp ok).2

private theorem orbit_eq (i : Nat) :
    walk word blank i = PowerTransfer.state (orbit band.word i) := by
  rw [← TurmiteLean.Highways.Memory.walk_blank]
  exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank i

theorem join (s : State) (m n : Nat) :
    walk word (walk word s m) n = walk word s (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step word) ih

private theorem allowed (z : Cell) (h : permit z = true) :
    ¬ LastFailure.Switch.Approach.sector z := by
  simp only [permit,decide_eq_true_eq,LastFailure.Switch.Approach.sector] at *
  omega

private theorem probes (z : Cell) (mem : z ∈ LastFailure.Switch.Approach.sample) :
    region keep grid z ∧
    (decode grid at62357120).symbols z =
      (LastFailure.Switch.Approach.box.expand LastFailure.Switch.Approach.initial).symbols z := by
  open LastFailure.Switch.Approach in
    have ok : (sample.all fun q => decide (grid.Inside q ∧ keep q = true ∧
        (decode grid at62357120).symbols q = (box.expand LastFailure.Switch.Approach.initial).symbols q)) =
        true := by decide +kernel
    have a := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
    exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩

private theorem injective {x y : TurmiteLean.Side}
    (h : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem enter (late : Late) (t : Nat)
    (prior : ∀ i, i < t → permit (pos word blank i) = true)
    (hit : Input (walk word blank t)) :
    Entrance (t+769664+72) := by
  obtain ⟨last,holds⟩ := late.transfer hit
  rw [join,orbit_eq] at last
  apply LastFailure.Switch.Approach.enter
  · refine ⟨?_,?_,?_⟩
    · rw [TurmiteLean.Highways.Frontier.shift_zero]
      exact last.cell.symm.trans (by decide +kernel)
    · apply injective
      exact last.heading.symm.trans (by decide +kernel)
    · intro z mem
      rw [TurmiteLean.Highways.Frontier.shift_zero]
      obtain ⟨inside,eq⟩ := probes z mem
      exact (last.field z inside).symm.trans eq
  intro i hi
  apply allowed
  change permit (PowerTransfer.state (orbit band.word i)).cell = true
  rw [← orbit_eq]
  by_cases early : i < t
  · exact prior i early
  have safe := (Bool.and_eq_true_iff.mp (holds (i-t) (by omega)).2).1
  rw [pos,join,show t+(i-t) = i by omega] at safe
  exact safe

end AtlasFrontier.SwitchGuard
