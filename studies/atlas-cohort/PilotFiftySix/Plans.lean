import PilotForty.Footprints
import PilotFiftySix.Frames

/-! The two first landings determine the necessary margins. Compare
512 samples spaced 16,384 moves apart, allowing any positive offset
up to 16,384 for the first sample after the previous checkpoint. -/
namespace AtlasFrontier.PilotFiftySix
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (addExit noneYet slots allSides radius)
open PilotForty (tight_sum)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def north := addExit noneYet 51253540 .north
def margins := addExit north 56975451 .east
def symmetric (n : Nat) := allSides (radius (margins n))

def Offset (d : Nat) := 1 ≤ d ∧ d ≤ 16384
def sample (d i : Nat) := 50331648 + 16384*i + d
def endpoints (d : Nat) := (List.range 512).map (sample d)
def cost (d : Nat) (s : Nat → Nat) := ((endpoints d).map s).sum

theorem sample_mem (d : Nat) {i : Nat} (hi : i < 512) :
    sample d i ∈ endpoints d := List.mem_map_of_mem (List.mem_range.mpr hi)

theorem endpoint {d t : Nat} (hd : Offset d) (h : t ∈ endpoints d) :
    50331648 < t ∧ t ≤ 58720256 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  unfold Offset at hd
  unfold sample
  omega

theorem cost_mono {d : Nat} {p q : Nat → Nat} (h : ∀ n ∈ endpoints d, p n ≤ q n) :
    cost d p ≤ cost d q := (tight_sum h).1

def levels := [1056,1089,1122]
def ask (t : Nat) := if t ≤ 51253540 then 1056 else if t ≤ 56975451 then 1089 else 1122

def shape (k : Nat) : Margins :=
  if k = 1056 then ⟨0,0,0,0⟩ else if k = 1089 then ⟨0,0,0,1⟩ else ⟨0,1,0,1⟩

theorem ask_spec (t : Nat) :
    slots grid0 (margins t) = ask t ∧ shape (ask t) = margins t ∧ ask t ∈ levels := by
  unfold ask margins north addExit noneYet
  repeat' first | omega | split
  all_goals exact ⟨rfl,rfl,by decide⟩

theorem counts : (endpoints 16384).length = 512 ∧ (endpoints 16384).head? = some 50348032 ∧
    (endpoints 16384).getLast? = some 58720256 ∧
    levels.map (fun k => (endpoints 16384).countP (fun n => slots grid0 (margins n) == k)) =
      [56,349,107] ∧
    [1056,1190].map (fun k =>
      (endpoints 16384).countP (fun n => slots grid0 (symmetric n) == k)) =
      [56,456] := by decide +kernel

theorem totals : cost 16384 (fun n => slots grid0 (symmetric n)) = 601776 ∧
    cost 16384 (fun n => slots grid0 (margins n)) = 559251 ∧ 601776 - 559251 = 42525 := by
  decide +kernel

end AtlasFrontier.PilotFiftySix
