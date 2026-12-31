import Sweep27.Census
import Sweep27.AllOrders
import Sweep27.Chain
import Sweep27.Group1
import Sweep27.Group2
import Sweep27.Group3
import Sweep27.Group4
import Sweep27.Group5
import Sweep27.Group6
import Sweep27.Group7
import Sweep27.Group8
import Sweep27.Group9

/-! Loss in an order is permanent. A saturated site can be displaced
before its next visit, even when that visit is nearly two million moves away. -/
namespace AtlasFrontier.SwitchGuard.Losses
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay Events
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 25165824) z ∧ rank (pos word blank) z 25165824 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ r.count = v :=
  complete_of Switch24.checked sx sy z v

theorem correct (r : Loss) (h : r ∈ rows) : r.Holds word 25165824 := by
  have first := (complete r.east r.north r.site r.count).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Loss.sound Landing.first_three first state26087424 test26088385 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26088448 test26089369 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26089472 test26089669 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26090496 test26091249 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26090496 test26091389 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26092544 test26093254 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26093568 test26093838 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26094080 test26094370 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26094592 test26095382 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26094592 test26095526 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26095616 test26095638 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26096640 test26097158 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26098688 test26098879 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26098688 test26099663 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26100736 test26101015 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26105856 test26106028 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26109952 test26110164 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26109952 test26110180 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26109952 test26110196 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26109952 test26110260 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26109952 test26110580 rfl (by decide)
  · exact Loss.sound Landing.first_three first state26109952 test26110581 rfl (by decide)
  · exact Loss.sound Landing.first_three first state27235201 test27235247 rfl (by decide)
  · exact Loss.sound Landing.first_three first state29136043 test29136052 rfl (by decide)
  · exact Loss.sound Landing.first_three first state29136043 test29136088 rfl (by decide)
  · exact Loss.sound Landing.first_three first state29136043 test29136104 rfl (by decide)
  · exact Loss.sound Landing.first_three first state29136043 test29136120 rfl (by decide)

theorem sharp (t : Nat) (lo : 25165824 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 25165824) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 29136120 ≤ t :=
  sharp_of Switch24.checked correct t lo

/-- The saturated southeast exception. The fourth visit is the first after loss. -/
theorem remote :
    (∀ t, 25165824 ≤ t → (Extreme true false (Reached word t) (446,395) ↔ t < 27235247)) ∧
    rank (pos word blank) (446,395) 27235246 = 3 ∧
    pos word blank 27235246 = (445,345) ∧ pos word blank 27235247 = (446,345) ∧
    ColumnEntry true false (446,395) (445,345) (446,345) ∧
    (∀ i, i ≤ 29136043 →
      (pos word blank i = (446,395) ↔ i ∈ [24792491,24792495,24792499,29136043])) ∧
    29136043 - 27235247 = 1900796 := by
  have h := correct r27235247 (by decide +kernel)
  refine ⟨h.2.2.2.1,(h.2.2.2.2 27235246 (by decide) (by decide)).1,h.2.1,h.2.2.1,
    by unfold ColumnEntry; decide,?_,by decide⟩
  intro i hi
  by_cases lt : i < 25165824
  · rw [(Switch24.previous i lt).2.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  by_cases last : i = 29136043
  · subst i
    exact iff_of_true landingThree (by decide)
  exact iff_of_false (avoid i (by omega) (by omega)).1 (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem other (i : Nat) :
    (i ≤ 26110849 → (pos word blank i = (443,394) ↔ i ∈ [24792481,24792485,26110849])) ∧
    (i < 29136043 → (pos word blank i = (-246,521) ↔ i = 24797647)) := by
  by_cases lt : i < 25165824
  · obtain ⟨a,_,b⟩ := Switch24.previous i lt
    constructor
    · intro _
      rw [a]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · intro _
      simpa only [List.mem_singleton] using b
  constructor
  · intro hi
    by_cases last : i = 26110849
    · subst i
      exact iff_of_true landingTwo (by decide)
    exact iff_of_false (avoidTwo i (by omega) (by omega)) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  · intro hi
    exact iff_of_false (avoid i (by omega) hi).2 (by omega)

def rest := walk word (decode thin EndSweep.at29136120) 32451336

theorem remaining : Middle ↔ Clean rest ∧ Input rest := by
  rw [Switch24.remaining]
  unfold Step24.remainder rest
  rw [← Switch24.checkpoint.1,← finish,join,join]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word EndSweep.at29136120 c 32451336) (ok : probe c = true) :
    Middle := Switch24.join_tail (interval.append tail) ok

theorem candidate (tail : Segment thin word EndSweep.at29136120 Candidate.proposed 32451336) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

end AtlasFrontier.SwitchGuard.Losses
