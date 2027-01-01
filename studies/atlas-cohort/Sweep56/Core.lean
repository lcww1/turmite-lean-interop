import Sweep56.Chain
import Sweep56.Census
import Sweep56.Group1
import Sweep56.Group2
import Sweep56.Group3
import Sweep56.Group4
import Sweep56.Group5
import Sweep56.Group6
import Sweep56.Group7
import Sweep56.Group8
import Sweep56.Group9
import Sweep56.Group10
import Sweep56.Group11

/-! Thirty-two old extremes are displaced on 32 different landings.
Sixteen of those landings also displace a more recent extreme. -/
namespace AtlasFrontier.SwitchGuard.Loss56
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
    (Extreme sx sy (Reached word 58720256) z ∧ rank (pos word blank) z 58720256 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ r.count = v :=
  complete_of Switch56.checked sx sy z v

def Passed (r : Loss) : Prop :=
  r.Holds word 58720256 ∧
  (r.time ≠ 58732216 → PanelTest.Evidence 58720256 lag r)

private theorem direct {r : Loss} (e : PanelTest.Evidence 58720256 lag r) : Passed r :=
  ⟨e.history,fun _ => e⟩

theorem correct (r : Loss) (h : r ∈ rows) : Passed r := by
  have first := (complete r.east r.north r.site r.count).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct (verified first state58724352 test58724958 rfl (by decide))
  · exact direct (verified first state58724352 test58725302 rfl (by decide))
  · exact direct (verified first state58724352 test58725322 rfl (by decide))
  · exact direct (verified first state58724352 test58725338 rfl (by decide))
  · exact direct (verified first state58724352 test58725354 rfl (by decide))
  · exact direct (verified first state58725376 test58725418 rfl (by decide))
  · exact direct (verified first state58725376 test58725434 rfl (by decide))
  · exact direct (verified first state58725376 test58725450 rfl (by decide))
  · exact direct (verified first state58725376 test58725466 rfl (by decide))
  · exact direct (verified first state58725376 test58725482 rfl (by decide))
  · exact direct (verified first state58725376 test58725498 rfl (by decide))
  · exact direct (verified first state58726400 test58726475 rfl (by decide))
  · exact direct (verified first state58727424 test58727491 rfl (by decide))
  · exact direct (verified first state58727424 test58727775 rfl (by decide))
  · exact direct (verified first state58728448 test58729371 rfl (by decide))
  · exact direct (verified first state58729472 test58729527 rfl (by decide))
  · exact direct (verified first state58731520 test58732060 rfl (by decide))
  · exact ⟨Loss.sound Landing.first_three first state58731520 test58732216 rfl (by decide),
      fun h => (h rfl).elim⟩
  · exact direct (verified first state58731520 test58732292 rfl (by decide))
  · exact direct (verified first state58732544 test58732856 rfl (by decide))
  · exact direct (verified first state58732544 test58733532 rfl (by decide))
  · exact direct (verified first state58733568 test58733612 rfl (by decide))
  · exact direct (verified first state58733568 test58733724 rfl (by decide))
  · exact direct (verified first state58734592 test58735212 rfl (by decide))
  · exact direct (verified first state58737664 test58737961 rfl (by decide))
  · exact direct (verified first state58737664 test58738649 rfl (by decide))
  · exact direct (verified first state58739712 test58739969 rfl (by decide))
  · exact direct (verified first state58745856 test58745930 rfl (by decide))
  · exact direct (verified first state58749952 test58750034 rfl (by decide))
  · exact direct (verified first state58749952 test58750050 rfl (by decide))
  · exact direct (verified first state58749952 test58750066 rfl (by decide))
  · exact direct (verified first state58749952 test58750130 rfl (by decide))

theorem history (r : Loss) (h : r ∈ rows) : r.Holds word 58720256 := (correct r h).1

theorem starts :
    Extreme false true (Reached word 58732215) (-309,602) ∧
    Extreme false true (Reached word 58732215) (-324,601) := by
  exact ⟨((history r58732216 (by decide +kernel)).2.2.2.1 _ (by decide)).mpr (by decide),
         ((history r58732292 (by decide +kernel)).2.2.2.1 _ (by decide)).mpr (by decide)⟩

/-- The departure at (−310,601) is already covered by (−324,601).
The arrival displaces a different site and no second loss is possible. -/
theorem away (u v : Bool) (z : Cell) :
    (Extreme u v (Reached word 58732215) z ∧ ¬ Extreme u v (Reached word 58732216) z) ↔
      u = false ∧ v = true ∧ z = (-309,602) := by
  have hist := history r58732216 (by decide +kernel)
  have lost : ¬ Extreme false true (Reached word 58732216) (-309,602) :=
    fun live => (by decide : ¬ (58732216 < 58732216)) ((hist.2.2.2.1 _ (by decide)).mp live)
  have fromSite : pos word blank 58732215 = (-310,601) := hist.2.1
  constructor
  · rintro ⟨e,f⟩
    obtain ⟨rfl,rfl⟩ := starts.1.unique_order lost (by decide) e f
    refine ⟨rfl,rfl,starts.1.unique_remote e ?_ ?_ lost f⟩
    · rw [fromSite]; decide
    · rw [fromSite]
      rintro rfl
      exact (by decide : (-324,601) ≠ ((-310,601) : Cell))
        (e.2 _ starts.2.1 (by decide))
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨starts.1,lost⟩

theorem exact_losses (r : Loss) (h : r ∈ rows) (u v : Bool) (z : Cell) :
    (Extreme u v (Reached word (r.time-1)) z ∧ ¬ Extreme u v (Reached word r.time) z) ↔
      u = r.east ∧ v = r.north ∧ z ∈ displaced r := by
  by_cases same : r.time = 58732216
  · have only : (rows.all fun s => decide (s.time = 58732216 → s = r58732216)) = true :=
      by decide +kernel
    have eq := (of_decide_eq_true (List.all_eq_true.mp only r h)) same
    subst r
    change _ ↔ u = false ∧ v = true ∧ z ∈ [((-309,602) : Cell)]
    rw [List.mem_singleton]
    exact away u v z
  · rw [((correct r h).2 same).classify]
    have eq : pair r = PanelTest.paired lag r := by simp [pair,same]
    unfold displaced
    rw [eq]
    cases PanelTest.paired lag r <;> simp

theorem read_iff (r : Loss) (h : r ∈ rows) (localStep : r.time ≠ 58732216) :
    (Extreme r.east r.north (Reached word (r.time-1)) (A r) ∧
      ¬ Extreme r.east r.north (Reached word r.time) (A r)) ↔
    old word blank (r.time-4) = 0 := ((correct r h).2 localStep).predict

theorem sharp (t : Nat) (lo : 58720256 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 58720256) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 58750130 ≤ t :=
  sharp_of Switch56.checked (fun r h => (correct r h).1) t lo

theorem endpoint :
    pos word blank 58750130 = (505,201) ∧ dir word blank 58750130 = .south := by
  rw [pos,dir,finish]
  exact ⟨rfl,rfl⟩

def rest := walk word (decode thin LastSouth.at58750130) 2837326

theorem remaining : Middle ↔ Clean rest ∧ Input rest := by
  rw [Switch56.remaining]
  unfold Step56.remainder rest
  rw [← Switch56.checkpoint.1,← finish,join,join]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word LastSouth.at58750130 c 2837326) (ok : probe c = true) :
    Middle := Switch56.join_tail (interval.append tail) ok

theorem candidate (tail : Segment thin word LastSouth.at58750130 Candidate.proposed 2837326) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

end AtlasFrontier.SwitchGuard.Loss56
