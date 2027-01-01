import PilotTwentyFour.Profile
import PilotThirtyTwo.Frames

/-! The starting frame is the least aligned frame at the old endpoint.
The five changes apply to prefixes strictly *after* the recorded landing. -/
namespace AtlasFrontier.PilotThirtyTwo
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (addExit noneYet slots allSides radius)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def east := addExit noneYet 27178147 .east
def north := addExit east 27300928 .north
def west := addExit north 28522757 .west
def south := addExit west 31241946 .south
def margins := addExit south 32973459 .east
def symmetric (n : Nat) := allSides (radius (margins n))

def endpoints := (List.range 512).map fun k => 25165824+(k+1)*16384
def cost (s : Nat → Nat) := (endpoints.map s).sum

theorem endpoint {t : Nat} (h : t ∈ endpoints) : 25165824 ≤ t ∧ t ≤ 33554432 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

theorem cost_mono {p q : Nat → Nat} (h : ∀ n ∈ endpoints, p n ≤ q n) :
    cost p ≤ cost q := by
  unfold cost
  suffices ∀ ns : List Nat, (∀ n ∈ ns, p n ≤ q n) → (ns.map p).sum ≤ (ns.map q).sum
      from this endpoints h
  intro ns
  induction ns with
  | nil => exact fun _ => Nat.le_refl _
  | cons n ns ih =>
    intro step
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (step n (by simp)) (ih (fun i hi => step i (by simp [hi])))

def levels := [625,650,676,702,729,756]
def ask (t : Nat) := if t ≤ 27178147 then 625 else if t ≤ 27300928 then 650
  else if t ≤ 28522757 then 676 else if t ≤ 31241946 then 702 else if t ≤ 32973459 then 729 else 756

def shape (k : Nat) : Margins :=
  if k = 625 then ⟨0,0,0,0⟩ else if k = 650 then ⟨0,1,0,0⟩
  else if k = 676 then ⟨0,1,0,1⟩ else if k = 702 then ⟨1,1,0,1⟩
  else if k = 729 then ⟨1,1,1,1⟩ else ⟨1,2,1,1⟩

theorem ask_spec (t : Nat) :
    slots grid0 (margins t) = ask t ∧ shape (ask t) = margins t ∧ ask t ∈ levels := by
  unfold ask margins south west north east addExit noneYet
  repeat' first | omega | split
  all_goals exact ⟨rfl,rfl,by decide⟩

theorem counts : endpoints.length = 512 ∧ endpoints.head? = some 25182208 ∧
    endpoints.getLast? = some 33554432 ∧
    levels.map (fun k => endpoints.countP (fun n => slots grid0 (margins n) == k)) =
      [122,8,74,166,106,36] ∧
    [625,729,841].map (fun k => endpoints.countP (fun n => slots grid0 (symmetric n) == k)) =
      [122,354,36] := by decide +kernel

theorem totals : cost (fun n => slots grid0 (symmetric n)) = 364592 ∧
    cost (fun n => slots grid0 (margins n)) = 352496 ∧ 364592 - 352496 = 12096 := by
  decide +kernel

theorem requests : endpoints.map ask =
    List.replicate 122 625 ++ List.replicate 8 650 ++ List.replicate 74 676 ++
    List.replicate 166 702 ++ List.replicate 106 729 ++ List.replicate 36 756 := by
  decide +kernel

def weighted (g : Nat → Nat) :=
  122*g 625 + 8*g 650 + 74*g 676 + 166*g 702 + 106*g 729 + 36*g 756

theorem cost_formula (g : Nat → Nat) : cost (fun t => g (ask t)) = weighted g := by
  change (endpoints.map (g ∘ ask)).sum = _
  rw [← List.map_map, requests]
  simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate_nat,
    weighted]

end AtlasFrontier.PilotThirtyTwo
