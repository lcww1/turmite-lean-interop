import PilotForty.Footprints
import PilotSixtyFour.Frames

/-! The three first landings determine the necessary margins. Compare
512 samples spaced 16,384 moves apart, allowing any positive offset
up to 16,384 for the first sample after the previous checkpoint. -/
namespace AtlasFrontier.PilotSixtyFour
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (addExit noneYet slots allSides radius)
open PilotForty (tight_sum)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def south := addExit noneYet 59485794 .south
def west := addExit south 62894485 .west
def margins := addExit west 63229020 .north
def symmetric (n : Nat) := allSides (radius (margins n))

def Offset (d : Nat) := 1 ≤ d ∧ d ≤ 16384
def sample (d i : Nat) := 58720256 + 16384*i + d
def endpoints (d : Nat) := (List.range 512).map (sample d)
def cost (d : Nat) (s : Nat → Nat) := ((endpoints d).map s).sum

theorem sample_mem (d : Nat) {i : Nat} (hi : i < 512) :
    sample d i ∈ endpoints d := List.mem_map_of_mem (List.mem_range.mpr hi)

theorem endpoint {d t : Nat} (hd : Offset d) (h : t ∈ endpoints d) :
    58720256 < t ∧ t ≤ 67108864 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  unfold Offset at hd
  unfold sample
  omega

theorem cost_mono {d : Nat} {p q : Nat → Nat} (h : ∀ n ∈ endpoints d, p n ≤ q n) :
    cost d p ≤ cost d q := (tight_sum h).1

def levels := [1122,1156,1190,1225]
def ask (t : Nat) := if t ≤ 59485794 then 1122 else if t ≤ 62894485 then 1156
  else if t ≤ 63229020 then 1190 else 1225

def shape (k : Nat) : Margins :=
  if k = 1122 then ⟨0,0,0,0⟩ else if k = 1156 then ⟨0,0,1,0⟩
  else if k = 1190 then ⟨1,0,1,0⟩ else ⟨1,0,1,1⟩

theorem ask_spec (t : Nat) :
    slots grid0 (margins t) = ask t ∧ shape (ask t) = margins t ∧ ask t ∈ levels := by
  unfold ask margins west south addExit noneYet
  repeat' first | omega | split
  all_goals exact ⟨rfl,rfl,by decide⟩

theorem counts : (endpoints 16384).length = 512 ∧ (endpoints 16384).head? = some 58736640 ∧
    (endpoints 16384).getLast? = some 67108864 ∧
    levels.map (fun k => (endpoints 16384).countP (fun n => slots grid0 (margins n) == k)) =
      [46,208,21,237] ∧
    [1122,1260].map (fun k =>
      (endpoints 16384).countP (fun n => slots grid0 (symmetric n) == k)) =
      [46,466] := by decide +kernel

theorem totals : cost 16384 (fun n => slots grid0 (symmetric n)) = 638772 ∧
    cost 16384 (fun n => slots grid0 (margins n)) = 607375 ∧ 638772 - 607375 = 31397 := by
  decide +kernel

end AtlasFrontier.PilotSixtyFour
