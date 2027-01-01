import PilotForty.Footprints
import PilotFortyEight.Frames

/-! The five first landings determine the necessary margins. Compare
512 samples spaced 16,384 moves apart, allowing any positive offset
up to 16,384 for the first sample after the previous checkpoint. -/
namespace AtlasFrontier.PilotFortyEight
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (addExit noneYet slots allSides radius)
open PilotForty (tight_sum)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def north := addExit noneYet 42693824 .north
def south := addExit north 42700994 .south
def east := addExit south 45173967 .east
def twice := addExit east 46178434 .south
def margins := addExit twice 49911361 .west
def symmetric (n : Nat) := allSides (radius (margins n))

def Offset (d : Nat) := 1 ≤ d ∧ d ≤ 16384
def sample (d i : Nat) := 41943040 + 16384*i + d
def endpoints (d : Nat) := (List.range 512).map (sample d)
def cost (d : Nat) (s : Nat → Nat) := ((endpoints d).map s).sum

theorem sample_mem (d : Nat) {i : Nat} (hi : i < 512) :
    sample d i ∈ endpoints d := List.mem_map_of_mem (List.mem_range.mpr hi)

theorem endpoint {d t : Nat} (hd : Offset d) (h : t ∈ endpoints d) :
    41943040 < t ∧ t ≤ 50331648 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  unfold Offset at hd
  unfold sample
  omega

theorem cost_mono {d : Nat} {p q : Nat → Nat} (h : ∀ n ∈ endpoints d, p n ≤ q n) :
    cost d p ≤ cost d q := (tight_sum h).1

def levels := [899,930,961,992,1024,1056]
def ask (t : Nat) := if t ≤ 42693824 then 899 else if t ≤ 42700994 then 930
  else if t ≤ 45173967 then 961 else if t ≤ 46178434 then 992 else if t ≤ 49911361 then 1024 else 1056

def shape (k : Nat) : Margins :=
  if k = 899 then ⟨0,0,0,0⟩ else if k = 930 then ⟨0,0,0,1⟩
  else if k = 961 then ⟨0,0,1,1⟩ else if k = 992 then ⟨0,1,1,1⟩
  else if k = 1024 then ⟨0,1,2,1⟩ else ⟨1,1,2,1⟩

theorem ask_spec (t : Nat) :
    slots grid0 (margins t) = ask t ∧ shape (ask t) = margins t ∧ ask t ∈ levels := by
  unfold ask margins twice east south north addExit noneYet
  repeat' first | omega | split
  all_goals exact ⟨rfl,rfl,by decide⟩

theorem counts : (endpoints 16384).length = 512 ∧ (endpoints 16384).head? = some 41959424 ∧
    (endpoints 16384).getLast? = some 50331648 ∧
    levels.map (fun k => (endpoints 16384).countP (fun n => slots grid0 (margins n) == k)) =
      [45,1,151,61,228,26] ∧
    [899,1023,1155].map (fun k =>
      (endpoints 16384).countP (fun n => slots grid0 (symmetric n) == k)) =
      [45,213,254] := by decide +kernel

theorem totals : cost 16384 (fun n => slots grid0 (symmetric n)) = 551724 ∧
    cost 16384 (fun n => slots grid0 (margins n)) = 507936 ∧ 551724 - 507936 = 43788 := by
  decide +kernel

end AtlasFrontier.PilotFortyEight
