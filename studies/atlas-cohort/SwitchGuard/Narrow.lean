import SwitchGuard.Handoff

/-! A cheaper cut when the storage frame itself proves the guard.
The width at the cut is 69 tiles. The final two tile columns of the
suffix frame are entirely new. Only 1,059 old tiles must be compared. -/
namespace AtlasFrontier.SwitchGuard
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open Approach (keep mask at61587456)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def thin : Replay.Frame := ⟨-561,-545,1104,1216,4⟩
def older := keys.filter fun k => decide (k%71 < 69)
def index (k : Nat) := k%71+69*(k/71)

def probe (c : Snapshot) :=
  decide (at61587456.cell = c.cell ∧ at61587456.heading = c.heading) &&
    older.all fun k => decide (at61587456.board.lookup k = c.board.lookup (index k))

theorem within (z : Cell) (h : thin.Inside z) : permit z = true := by
  simp only [permit,decide_eq_true_eq,thin,Replay.Frame.Inside] at *
  omega

theorem address (z : Cell) (h : grid.Inside z) :
    (thin.Inside z ↔ tile grid z % 71 < 69) ∧ tile thin z = index (tile grid z) := by
  simp only [grid,thin,Replay.Frame.Inside,index,tile] at *
  omega

theorem number : older.length = 1059 := by decide +kernel

theorem added : ∀ k ∈ keys, 69 ≤ k%71 → at61587456.board.lookup k = 0 := by
  decide +kernel

theorem compatible {c : Snapshot} (ok : probe c = true) : Input (decode thin c) := by
  simp only [probe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro z hz
  have actual := coverage z hz
  obtain ⟨fit,eq⟩ := address z hz.1
  change SparseReplay.read grid _ z = SparseReplay.read thin _ z
  unfold SparseReplay.read
  rw [ite_eq_left hz.1]
  by_cases h : thin.Inside z
  · rw [ite_eq_left h,eq,ok.2 _ (List.mem_filter.mpr ⟨actual,decide_eq_true (fit.mp h)⟩)]
    rfl
  rw [ite_eq_right h,added _ actual (Nat.le_of_not_gt (mt fit.mpr h))]
  simp [Replay.Frame.digit]

theorem narrow {t : Nat} {c : Snapshot} (suffix : Late)
    (chain : Segment thin word initial c t) (ok : probe c = true) :
    LastFailure.Switch.Entrance (t+769664+72) := by
  obtain ⟨endpt,guard⟩ := (of_frame chain within).from_blank
  apply enter suffix t guard
  rw [endpt]
  exact compatible ok

end AtlasFrontier.SwitchGuard
