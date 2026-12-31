import Sweep48.Chain
import Sweep48.Census
import Sweep48.Group1
import Sweep48.Group2
import Sweep48.Group3
import Sweep48.Group4
import Sweep48.Group5
import Sweep48.Group6
import Sweep48.Group7
import Sweep48.Group8
import Sweep48.Group9
import Sweep48.Group10
import Sweep48.Group11

/-! Thirty-one old extremes are displaced on 31 different landings.
Sixteen of those landings also displace a more recent extreme. -/
namespace AtlasFrontier.SwitchGuard.Loss48
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay Events
open PanelTest (verified)
open Loss40 (A)
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 50331648) z ∧ rank (pos word blank) z 50331648 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ r.count = v :=
  complete_of Switch48.checked sx sy z v

theorem correct (r : Loss) (h : r ∈ rows) : PanelTest.Evidence 50331648 lag r := by
  have first := (complete r.east r.north r.site r.count).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified first state50331648 test50332095 rfl (by decide)
  · exact verified first state50331648 test50332251 rfl (by decide)
  · exact verified first state50333696 test50334568 rfl (by decide)
  · exact verified first state50334720 test50334832 rfl (by decide)
  · exact verified first state50335232 test50335396 rfl (by decide)
  · exact verified first state50336000 test50336072 rfl (by decide)
  · exact verified first state50336000 test50336152 rfl (by decide)
  · exact verified first state50336000 test50336264 rfl (by decide)
  · exact verified first state50337536 test50337752 rfl (by decide)
  · exact verified first state50339840 test50340237 rfl (by decide)
  · exact verified first state50340864 test50340925 rfl (by decide)
  · exact verified first state50341888 test50342245 rfl (by decide)
  · exact verified first state50347008 test50347942 rfl (by decide)
  · exact verified first state50351104 test50352046 rfl (by decide)
  · exact verified first state50351104 test50352062 rfl (by decide)
  · exact verified first state50351104 test50352078 rfl (by decide)
  · exact verified first state50352128 test50352142 rfl (by decide)
  · exact verified first state52329472 test52330140 rfl (by decide)
  · exact verified first state52329472 test52330452 rfl (by decide)
  · exact verified first state52329472 test52330488 rfl (by decide)
  · exact verified first state52329472 test52330504 rfl (by decide)
  · exact verified first state52330496 test52330520 rfl (by decide)
  · exact verified first state52330496 test52330584 rfl (by decide)
  · exact verified first state52330496 test52330600 rfl (by decide)
  · exact verified first state52330496 test52330616 rfl (by decide)
  · exact verified first state52330496 test52330632 rfl (by decide)
  · exact verified first state52330496 test52330648 rfl (by decide)
  · exact verified first state52330496 test52330664 rfl (by decide)
  · exact verified first state52330496 test52331445 rfl (by decide)
  · exact verified first state52331520 test52332429 rfl (by decide)
  · exact verified first state52332544 test52332729 rfl (by decide)

/-- These are all losses at the listed clocks, across all four orders. -/
theorem exact_losses (r : Loss) (h : r ∈ rows) (u v : Bool) (z : Cell) :
    (Extreme u v (Reached word (r.time-1)) z ∧ ¬ Extreme u v (Reached word r.time) z) ↔
      u = r.east ∧ v = r.north ∧ z ∈ displaced r := by
  rw [(correct r h).classify]
  unfold displaced
  change _ ∧ _ ∧ (_ ∨ _ ∧ pair r = true) ↔ _
  cases pair r <;> simp

theorem read_iff (r : Loss) (h : r ∈ rows) :
    (Extreme r.east r.north (Reached word (r.time-1)) (A r) ∧
      ¬ Extreme r.east r.north (Reached word r.time) (A r)) ↔
    old word blank (r.time-4) = 0 := (correct r h).predict

theorem sharp (t : Nat) (lo : 50331648 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 50331648) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 52332729 ≤ t :=
  sharp_of Switch48.checked (fun r h => (correct r h).history) t lo

theorem endpoint :
    pos word blank 52332729 = (359,566) ∧ dir word blank 52332729 = .east := by
  rw [pos,dir,finish]
  exact ⟨rfl,rfl⟩

def rest := walk word (decode thin LastEast.at52332729) 9254727

theorem remaining : Middle ↔ Clean rest ∧ Input rest := by
  rw [Switch48.remaining]
  unfold Step48.remainder rest
  rw [← Switch48.checkpoint.1,← finish,join,join]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word LastEast.at52332729 c 9254727) (ok : probe c = true) :
    Middle := Switch48.join_tail (interval.append tail) ok

theorem candidate (tail : Segment thin word LastEast.at52332729 Candidate.proposed 9254727) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

end AtlasFrontier.SwitchGuard.Loss48
