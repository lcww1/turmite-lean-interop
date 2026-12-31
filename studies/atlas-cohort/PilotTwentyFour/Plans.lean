import PilotTwentyFour.Profile

/-! The two starting frames differ by one tile at the east and south
edges. The smaller one is the preceding proof's least aligned rectangle. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop
open PilotSixteen (Margins)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def small : Replay.Frame := ⟨-176,-176,336,352,4⟩

def west := addExit noneYet 17252713 .west
def east := addExit west 20437979 .east
def twice := addExit east 22982141 .west
def top := addExit twice 23052416 .north
def margins := addExit top 23622218 .south
def symmetric (n : Nat) := allSides (radius (margins n))

def extraEast := addExit west 17371007 .east
def extraSouth := addExit extraEast 18503910 .south
def eastAgain := addExit extraSouth 20437979 .east
def twiceSmall := addExit eastAgain 22982141 .west
def topSmall := addExit twiceSmall 23052416 .north
def least := addExit topSmall 23622218 .south

def endpoints := (List.range 512).map fun k => 16777216+(k+1)*16384
def cost (s : Nat → Nat) := (endpoints.map s).sum

theorem endpoint {t : Nat} (h : t ∈ endpoints) : 16777216 ≤ t ∧ t ≤ 25165824 := by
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

theorem counts : endpoints.length = 512 ∧ endpoints.head? = some 16793600 ∧
    endpoints.getLast? = some 25165824 ∧
    [506,529,552,575,600,625].map
      (fun k => endpoints.countP (fun n => slots grid0 (margins n) == k)) =
      [29,194,155,5,34,95] ∧
    [462,484,506,529,552,575,600,625].map
      (fun k => endpoints.countP (fun n => slots small (least n) == k)) =
      [29,7,69,118,155,5,34,95] := by decide +kernel

theorem totals : cost (fun n => slots grid0 (symmetric n)) = 318142 ∧
    cost (fun n => slots grid0 (margins n)) = 285510 ∧
    cost (fun n => slots small (least n)) = 282332 ∧
    318142 - 285510 = 32632 ∧ 285510 - 282332 = 3178 := by decide +kernel

/-- Once the second hidden margin has been used, the two independent
constructions always give exactly the same rectangle. -/
theorem identical (n : Nat) (h : 18503910 < n) :
    grow grid0 (margins n) = grow small (least n) := by
  unfold margins least
  by_cases h23622218 : n ≤ 23622218
  case neg => simp only [addExit,ite_eq_right h23622218]; rfl
  simp only [addExit,ite_eq_left h23622218]
  unfold top topSmall
  by_cases h23052416 : n ≤ 23052416
  case neg => simp only [addExit,ite_eq_right h23052416]; rfl
  simp only [addExit,ite_eq_left h23052416]
  unfold twice twiceSmall
  by_cases h22982141 : n ≤ 22982141
  case neg => simp only [addExit,ite_eq_right h22982141]; rfl
  simp only [addExit,ite_eq_left h22982141]
  unfold east eastAgain
  by_cases h20437979 : n ≤ 20437979
  case neg => simp only [addExit,ite_eq_right h20437979]; rfl
  simp only [addExit,ite_eq_left h20437979]
  unfold west extraSouth
  simp only [addExit,ite_eq_right (show ¬n ≤ 17252713 by omega),
    ite_eq_right (Nat.not_le_of_lt h)]
  rfl

end AtlasFrontier.PilotTwentyFour
