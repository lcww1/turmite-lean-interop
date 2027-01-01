import PilotForty.Menu
import PilotForty.Frames

/-! The starting frame is the least aligned frame at the old endpoint.
The five changes apply to prefixes strictly *after* the recorded landing. -/
namespace AtlasFrontier.PilotForty
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (addExit noneYet slots allSides radius)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def west := addExit noneYet 33628949 .west
def north := addExit west 34893276 .north
def south := addExit north 36100430 .south
def east := addExit south 37128923 .east
def margins := addExit east 41499109 .west
def symmetric (n : Nat) := allSides (radius (margins n))

def endpoints := (List.range 512).map fun k => 33554432+(k+1)*16384
def cost (s : Nat → Nat) := (endpoints.map s).sum

theorem endpoint {t : Nat} (h : t ∈ endpoints) : 33554432 ≤ t ∧ t ≤ 41943040 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

theorem cost_mono {p q : Nat → Nat} (h : ∀ n ∈ endpoints, p n ≤ q n) :
    cost p ≤ cost q := by
  exact (tight_sum h).1

def levels := [756,783,812,841,870,899]
def ask (t : Nat) := if t ≤ 33628949 then 756 else if t ≤ 34893276 then 783
  else if t ≤ 36100430 then 812 else if t ≤ 37128923 then 841 else if t ≤ 41499109 then 870 else 899

def shape (k : Nat) : Margins :=
  if k = 756 then ⟨0,0,0,0⟩ else if k = 783 then ⟨1,0,0,0⟩
  else if k = 812 then ⟨1,0,0,1⟩ else if k = 841 then ⟨1,0,1,1⟩
  else if k = 870 then ⟨1,1,1,1⟩ else ⟨2,1,1,1⟩

theorem ask_spec (t : Nat) :
    slots grid0 (margins t) = ask t ∧ shape (ask t) = margins t ∧ ask t ∈ levels := by
  unfold ask margins east south north west addExit noneYet
  repeat' first | omega | split
  all_goals exact ⟨rfl,rfl,by decide⟩

theorem counts : endpoints.length = 512 ∧ endpoints.head? = some 33570816 ∧
    endpoints.getLast? = some 41943040 ∧
    levels.map (fun k => endpoints.countP (fun n => slots grid0 (margins n) == k)) =
      [4,77,74,63,266,28] ∧
    [756,870,992].map (fun k => endpoints.countP (fun n => slots grid0 (symmetric n) == k)) =
      [4,480,28] := by decide +kernel

theorem totals : cost (fun n => slots grid0 (symmetric n)) = 448400 ∧
    cost (fun n => slots grid0 (margins n)) = 432978 ∧ 448400 - 432978 = 15422 := by
  decide +kernel

theorem requests : endpoints.map ask =
    List.replicate 4 756 ++ List.replicate 77 783 ++ List.replicate 74 812 ++
    List.replicate 63 841 ++ List.replicate 266 870 ++ List.replicate 28 899 := by
  decide +kernel

def weighted (g : Nat → Nat) :=
  4*g 756 + 77*g 783 + 74*g 812 + 63*g 841 + 266*g 870 + 28*g 899

theorem cost_formula (g : Nat → Nat) : cost (fun t => g (ask t)) = weighted g := by
  change (endpoints.map (g ∘ ask)).sum = _
  rw [← List.map_map, requests]
  simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate_nat,
    weighted]

end AtlasFrontier.PilotForty
