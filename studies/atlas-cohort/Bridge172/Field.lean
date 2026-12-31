import Bridge172.Suffix
import Bridge172.Separation

/-! The southeast corner has exactly one exception. The exceptional
site is still marked after the early departures and is visited again.
All positive-time offsets in this file refer to T = 100,393,112. -/

namespace AtlasFrontier.Bridge172
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band a0)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def safe (z : Cell) : Prop :=
  251 ≤ z.1 ∧ z.2 ≤ -256 ∧ (252 ≤ z.1 ∨ z.2 ≤ -257)
instance : DecidablePred safe := fun z => by unfold safe; infer_instance

theorem southeast : Corner.Closed true false safe := by
  intro z hz y hx hy
  simp only [Corner.orient,Bool.false_eq_true,ite_false,ite_true,safe] at *
  omega

theorem stable (z : Cell) (mem : safe z) : safe (shift (2,-2) z) := by
  apply southeast _ mem
  all_goals simp [Corner.orient,shift] <;> omega

theorem mixed : ∃ i, i < (ant band).turns.length ∧ letter (ant band) 0 ≠ letter (ant band) i :=
  ⟨2,by decide⟩

/-- Test the board after the departure at T + 172. -/
abbrev sampled := cut 325 (by decide)
def inspection : TurmiteLean.Highways.Frontier.Panel := ⟨251,-313,56,58⟩

theorem checked :
    (inspection.cells.all fun z => decide (safe z → read grid sampled.board z = 0)) =
      true := by decide +kernel

theorem blank_field {z : Cell} (hz : safe z) : read grid sampled.board z = 0 := by
  by_cases mem : grid.Inside z
  · have inside : inspection.Inside z := by
      change (⟨-316,-313,623,627,4⟩ : Replay.Frame).Inside z at mem
      simp only [safe,inspection,TurmiteLean.Highways.Frontier.Panel.Inside,Replay.Frame.Inside] at *
      omega
    exact of_decide_eq_true (List.all_eq_true.mp checked _ (inspection.covers inside)) hz
  simp [SparseReplay.read,mem]

theorem exception : sampled.cell = (247,-252) ∧ read grid sampled.board (251,-256) = 1 :=
  by decide +kernel

def path := departures band 172 a0
def moved (i : Nat) := shift (scale (2,-2) (i/172)) (path[i%172]?.getD (0,0))

theorem repeat_cell : moved 125 = (251,-256) ∧ moved 597 = (251,-256) := by decide +kernel

theorem inside :
    ((List.range 172).all fun i => decide (safe (moved (598+i)))) = true := by decide +kernel

end AtlasFrontier.Bridge172
