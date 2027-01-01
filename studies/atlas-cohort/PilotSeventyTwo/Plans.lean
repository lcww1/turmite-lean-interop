import PilotForty.Footprints
import PilotSeventyTwo.Frames

/-! The three first landings determine the necessary margins. Compare
512 samples spaced 16,384 moves apart, allowing any positive offset
up to 16,384 for the first sample after the previous checkpoint. -/
namespace AtlasFrontier.PilotSeventyTwo
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (addExit noneYet slots allSides radius)
open PilotForty (tight_sum)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def east := addExit noneYet 72700147 .east
def north := addExit east 73676440 .north
def margins := addExit north 75281045 .west
def symmetric (n : Nat) := allSides (radius (margins n))

def Offset (d : Nat) := 1 ≤ d ∧ d ≤ 16384
def sample (d i : Nat) := 67108864 + 16384*i + d
def endpoints (d : Nat) := (List.range 512).map (sample d)
def cost (d : Nat) (s : Nat → Nat) := ((endpoints d).map s).sum

theorem sample_mem (d : Nat) {i : Nat} (hi : i < 512) :
    sample d i ∈ endpoints d := List.mem_map_of_mem (List.mem_range.mpr hi)

theorem endpoint {d t : Nat} (hd : Offset d) (h : t ∈ endpoints d) :
    67108864 < t ∧ t ≤ 75497472 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  unfold Offset at hd
  unfold sample
  omega

theorem cost_mono {d : Nat} {p q : Nat → Nat} (h : ∀ n ∈ endpoints d, p n ≤ q n) :
    cost d p ≤ cost d q := (tight_sum h).1

def levels := [1225,1260,1296,1332]
def ask (t : Nat) := if t ≤ 72700147 then 1225 else if t ≤ 73676440 then 1260
  else if t ≤ 75281045 then 1296 else 1332

def shape (k : Nat) : Margins :=
  if k = 1225 then ⟨0,0,0,0⟩ else if k = 1260 then ⟨0,1,0,0⟩
  else if k = 1296 then ⟨0,1,0,1⟩ else ⟨1,1,0,1⟩

theorem ask_spec (t : Nat) :
    slots grid0 (margins t) = ask t ∧ shape (ask t) = margins t ∧ ask t ∈ levels := by
  unfold ask margins north east addExit noneYet
  repeat' first | omega | split
  all_goals exact ⟨rfl,rfl,by decide⟩

theorem counts : (endpoints 16384).length = 512 ∧ (endpoints 16384).head? = some 67125248 ∧
    (endpoints 16384).getLast? = some 75497472 ∧
    levels.map (fun k => (endpoints 16384).countP (fun n => slots grid0 (margins n) == k)) =
      [341,59,98,14] ∧
    [1225,1369].map (fun k =>
      (endpoints 16384).countP (fun n => slots grid0 (symmetric n) == k)) =
      [341,171] := by decide +kernel

theorem totals : cost 16384 (fun n => slots grid0 (symmetric n)) = 651824 ∧
    cost 16384 (fun n => slots grid0 (margins n)) = 637721 ∧ 651824 - 637721 = 14103 := by
  decide +kernel

end AtlasFrontier.PilotSeventyTwo
