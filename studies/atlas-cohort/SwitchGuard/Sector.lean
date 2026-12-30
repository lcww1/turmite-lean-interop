import SwitchGuard.Handoff
import TurmiteInterop.Corner

/-! A second way to establish the guard. A mixed word cannot hide
all visits to this entire quadrant when the two endpoints are outside.
The result is specific to a corner-closed set and a blank start. -/
namespace AtlasFrontier.SwitchGuard
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open TurmiteLean.Highways (orbit)
open LastFailure.Switch
open LastFailure.Switch.Approach (sector sample box)
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
attribute [local irreducible] orbit

theorem southeast : Itinerary.Corner.Closed true false sector := by
  intro z hz y hx hy
  simp only [Itinerary.Corner.orient,sector,ite_true,Bool.false_eq_true,ite_false] at *
  omega

theorem mixed : ∃ i, i < word.turns.length ∧ letter word 0 ≠ letter word i :=
  ⟨3,by decide,by decide⟩

def Clean (s : State) := ∀ z, sector z → s.symbols z = 0

theorem clean_iff (t : Nat) (outside : ¬ sector (pos word blank t)) :
    Clean (walk word blank t) ↔ ∀ i, i < t → permit (pos word blank i) = true := by
  constructor
  · intro clean i hi
    have no := southeast.untouched mixed (by decide) outside clean i hi
    simp only [permit,sector,decide_eq_true_eq] at *
    omega
  · intro ok z hz
    apply GuardedReplay.untouched ok
    simp only [permit,sector,decide_eq_false_iff_not] at *
    omega

/-- Whole tiles exactly aligned with the quadrant inside the frame. -/
def cornerKeys := (List.range 106).map fun i => 69+i%2+71*(i/2)
def zeroTiles (b : Snapshot) := cornerKeys.all fun k => decide (b.board.lookup k = 0)

theorem count_corner : cornerKeys.length = 106 ∧ cornerKeys.Nodup := by decide +kernel

theorem covers (z : Cell) (inside : grid.Inside z) (bad : sector z) :
    tile grid z ∈ cornerKeys := by
  let k := tile grid z
  refine List.mem_map.mpr ⟨2*(k/71)+(k%71-69),List.mem_range.mpr ?_,?_⟩ <;>
    simp only [k,grid,tile,Replay.Frame.Inside,sector] at * <;> omega

theorem clean {b : Snapshot} (ok : zeroTiles b = true) : Clean (decode grid b) := by
  intro z hz
  change SparseReplay.read grid b.board z = 0
  unfold SparseReplay.read
  split
  · rename_i h
    have eq := of_decide_eq_true (List.all_eq_true.mp ok _ (covers z h hz))
    rw [eq]
    simp [Replay.Frame.digit]
  rfl

/-- The whole guarded suffix can also be recovered without an
avoidance premise. Only the trajectory endpoint is required. -/
theorem endpoint (late : Late) (t : Nat) (hit : Input (walk word blank t))
    (zero : Clean (walk word blank t)) : Entrance (t+769664+72) := by
  have finish : ¬ sector (pos word blank t) := by
    unfold pos
    rw [← hit.cell]
    decide +kernel
  exact enter late t ((clean_iff t finish).mp zero) hit

theorem full_cut (late : Late) (t : Nat) {b : Snapshot}
    (reach : walk word blank t = decode grid b)
    (ok : check b = true) (zero : zeroTiles b = true) : Entrance (t+769664+72) := by
  apply endpoint late
  · rw [reach]
    exact matches_at ok
  · rw [reach]
    exact clean zero

/-- At the final 72-move approach compare the pose and 154 phases,
then test the 106 tiles of the entire sector. -/
def gate (b : Snapshot) :=
  decide (b.cell = (542,306) ∧ b.heading = .south) &&
  (sample.all fun z => decide ((decode grid b).symbols z =
    (box.expand LastFailure.Switch.Approach.initial).symbols z)) &&
  zeroTiles b

private theorem equation (i : Nat) :
    walk word blank i = PowerTransfer.state (orbit band.word i) := by
  rw [← TurmiteLean.Highways.Memory.walk_blank]
  exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank i

private theorem inj {x y : TurmiteLean.Side}
    (h : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem last72 (t : Nat) {b : Snapshot}
    (reach : walk word blank t = decode grid b)
    (ok : gate b = true) : Entrance (t+72) := by
  have loc := (Bool.and_eq_true_iff.mp ok)
  have pieces := Bool.and_eq_true_iff.mp loc.1
  have pose := of_decide_eq_true pieces.1
  have finish : ¬ sector (pos word blank t) := by
    rw [pos,reach]
    change ¬ sector b.cell
    rw [pose.1]
    decide
  have avoid := southeast.untouched mixed (by decide) finish
    (show Clean (walk word blank t) by rw [reach]; exact clean loc.2)
  rw [equation] at reach
  apply LastFailure.Switch.Approach.enter
  · refine ⟨?_,?_,?_⟩
    · rw [TurmiteLean.Highways.Frontier.shift_zero]
      exact (congrArg State.cell reach).trans pose.1
    · apply inj
      exact (congrArg State.heading reach).trans pose.2
    · intro z hz
      rw [TurmiteLean.Highways.Frontier.shift_zero]
      exact (congrArg (fun s : State => s.symbols z) reach).trans
        (of_decide_eq_true (List.all_eq_true.mp pieces.2 _ hz))
  intro i hi
  have h := avoid i hi
  rw [pos,equation] at h
  exact h

/-- Exercise both tests on the projected inputs. These equalities carry
no assertion that either reduced board is the full orbit endpoint. -/
theorem projections :
    check Approach.at61587456 = true ∧ zeroTiles Approach.at61587456 = true ∧
    gate Approach.at62357120 = true := by decide +kernel

theorem reject :
    gate { Approach.at62357120 with board := Approach.at62357120.board.write 69 1 } = false ∧
    gate { Approach.at62357120 with heading := .north } = false := by decide +kernel
end AtlasFrontier.SwitchGuard
