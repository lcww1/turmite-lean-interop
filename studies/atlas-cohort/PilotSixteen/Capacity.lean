import PilotSixteen.Frames
import PilotEight.Profile
import TurmiteInterop.CornerHistory

/-! Compare four separately chosen tile margins. The frame of the
8,388,608-move pilot is the common starting point. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open PilotEight (Fits WestExit)
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- A rectangle contains the entire reached path of a mixed square ant
exactly when it contains the endpoints and the current nonzero tape.
The head at the stated time is included, even if the next write is later. -/
theorem history_frame_iff {w : Word} (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (t : Nat) (f : Replay.Frame) :
    (∀ i, i ≤ t → f.Inside (pos w blank i)) ↔
    ∀ z, Visible (walk w blank t) z → f.Inside z := by
  constructor
  · intro h z hz
    obtain ⟨i,le,rfl⟩ := visible_reached hz
    exact h i le
  intro h i hi
  let z := pos w blank i
  have self : Reached w t z := ⟨i,hi,rfl⟩
  obtain ⟨a,ha,la⟩ := ((beyond_closed false false z).history_iff mix t).mp
    ⟨z,self,Int.le_refl _,Int.le_refl _⟩
  obtain ⟨b,hb,lb⟩ := ((beyond_closed true true z).history_iff mix t).mp
    ⟨z,self,Int.le_refl _,Int.le_refl _⟩
  have lower := h a ha
  have upper := h b hb
  simp only [Replay.Frame.Inside, Beyond, orient, z] at la lb lower upper ⊢
  simp at la lb
  omega

/-- Margins are independent nonnegative numbers of whole 16-cell tiles. -/
structure Margins where
  west : Nat
  east : Nat
  south : Nat
  north : Nat

def Margins.frame (m : Margins) : Replay.Frame :=
  ⟨-160 - 16*m.west, -176 - 16*m.south, 320+16*(m.west+m.east), 336+16*(m.south+m.north), 4⟩

def Margins.slots (m : Margins) := (20+m.west+m.east)*(21+m.south+m.north)

def Holds (w : Word) (m : Margins) (t : Nat) : Prop :=
  ∀ i, i < t → m.frame.Inside (pos w blank i)

/-- Number of tile slots, summed over 512 new endpoints. -/
def endpoints : List Nat := (List.range 512).map fun i => 8388608+(i+1)*16384

def capacity (plan : Nat → Margins) := (endpoints.map fun t => (plan t).slots).sum

def both (t : Nat) : Margins :=
  if t ≤ 12247105 then ⟨0,0,0,0⟩ else ⟨1,1,1,1⟩

def needed (t : Nat) : Margins :=
  if t ≤ 12247105 then ⟨0,0,0,0⟩ else
  if t ≤ 15566608 then ⟨1,0,0,0⟩ else ⟨1,0,0,1⟩

theorem endpoints_bound {t : Nat} (h : t ∈ endpoints) : t ≤ 16777216 := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp mem
  omega

theorem monotone {a b : Nat → Margins} (h : ∀ t ∈ endpoints, (a t).slots ≤ (b t).slots) :
    capacity a ≤ capacity b := by
  unfold capacity
  suffices ∀ ts : List Nat, (∀ n ∈ ts, (a n).slots ≤ (b n).slots) →
      (ts.map fun n => (a n).slots).sum ≤ (ts.map fun n => (b n).slots).sum
      from this endpoints h
  intro ts
  induction ts with
  | nil => exact fun _ => Nat.le_refl _
  | cons t ts ih =>
    intro step
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (step t (by simp)) (ih (fun i hi => step i (by simp [hi])))

theorem totals : endpoints.length = 512 ∧ endpoints.head? = some 8404992 ∧
    endpoints.getLast? = some 16777216 ∧
    [420,441,462].map (fun k => endpoints.countP (fun t => (needed t).slots == k)) =
      [235,203,74] ∧
    capacity needed = 222411 ∧ capacity both = 238862 ∧
    capacity (fun _ => ⟨1,1,1,1⟩) = 259072 ∧
    capacity both - capacity needed = 16451 := by decide +kernel

end AtlasFrontier.PilotSixteen
