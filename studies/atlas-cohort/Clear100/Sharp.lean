import Clear100.Corner
import Mega100.Visits

/-! The first clear cut of the observation-based visit plan, conditional
only on the same checkpoint as Mega100.Times. The root Clear100 supplies
that checkpoint. No historical replay is needed for the clearance test. -/

namespace AtlasFrontier.Clear100
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open Mega56Handoff (grid cut)
open Mega100.Times (Prior X atCut base degree translated_pos key_degree)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] walk

/-- Two southwest quadrants. Only the 2 × 5 notch in the corner of the
larger bounding quadrant can contain earlier marks. -/
def safe (z : Cell) : Prop :=
  z.1 ≤ -304 ∧ z.2 ≤ -187 ∧ (z.1 ≤ -306 ∨ z.2 ≤ -192)
instance : DecidablePred safe := fun z => by unfold safe; infer_instance

theorem southwest : Corner.Closed false false safe := by
  intro z hz y hx hy
  simp only [Corner.orient,Bool.false_eq_true,ite_false,safe] at *
  omega

theorem mixed : ∃ i, i < (ant band).turns.length ∧ letter (ant band) 0 ≠ letter (ant band) i :=
  ⟨2,by decide⟩

/-- The intersection with the frame lies in these 1,246 cells. -/
def inspection : TurmiteLean.Highways.Frontier.Panel := ⟨-317,-275,14,89⟩

theorem checked :
    (inspection.cells.all fun z => decide (safe z → read grid (cut 220 (by decide)).board z = 0)) =
      true := by decide +kernel

theorem blank_field {z : Cell} (hz : safe z) : read grid (cut 220 (by decide)).board z = 0 := by
  by_cases mem : grid.Inside z
  · have inside : inspection.Inside z := by
      change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside z at mem
      simp only [safe,inspection,TurmiteLean.Highways.Frontier.Panel.Inside,Replay.Frame.Inside] at *
      omega
    exact of_decide_eq_true (List.all_eq_true.mp checked _ (inspection.covers inside)) hz
  simp [SparseReplay.read,mem]

theorem stop : (cut 220 (by decide)).cell = (-304,-184) := by decide +kernel

theorem repeat_cell :
    (cut 166 (by decide)).cell = (-305,-191) ∧
    (cut 482 (by decide)).cell = (-305,-191) := by decide +kernel

def moved (i : Nat) := shift (scale (-2,-2) (i/208)) (base (i%208))

theorem inside :
    ((List.range 208).all fun i => decide (safe (moved (472+i)))) = true := by decide +kernel

variable (pre : Prior)
include pre

/-- No hidden multiple of sixteen visits. The earlier times include the
departure exactly one period after the observation onset. -/
theorem earlier (u : Nat) (hu : u ≤ 102375643) : ¬safe (X u) := by
  have reached : walk (ant band) blank 102375644 = decode grid (cut 220 (by decide)) :=
    (atCut pre 220 (by decide)).from_blank.1
  have endOff : ¬safe (X 102375644) := by
    unfold X pos
    rw [reached]
    change ¬safe (cut 220 (by decide)).cell
    rw [stop]
    decide
  apply southwest.untouched mixed (by decide) endOff _ u (by omega)
  intro z hz
  unfold ink
  rw [reached]
  exact blank_field hz

theorem twice :
    X 102375590 = (-305,-191) ∧ X 102375906 = (-305,-191) :=
  ⟨(congrArg State.cell (atCut pre 166 (by decide)).from_blank.1).trans repeat_cell.1,
   (congrArg State.cell (atCut pre 482 (by decide)).from_blank.1).trans repeat_cell.2⟩

theorem moved_eq (i : Nat) : X (102375435+i) = moved i := by
  have h := Mega100.Times.copy pre (i/208) (i%208) (Nat.mod_lt _ (by decide))
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  exact h

omit pre in
theorem stable (z : Cell) (mem : safe z) (k : Nat) : safe (shift (scale (-2,-2) k) z) := by
  apply southwest _ mem
  all_goals simp [Corner.orient,shift,scale] <;> omega

theorem translated_block (i k : Nat) :
    X (102375435+(472+i)+208*k) = shift (scale (-2,-2) k) (moved (472+i)) :=
  (iterate (translated_pos pre) k (102375435+(472+i)) (by omega)).trans
    (congrArg (shift (scale (-2,-2) k)) (moved_eq pre _))

omit pre in
theorem forward {Y : Nat → Cell} (Z : Nat → Cell)
    (step : ∀ i k, Y (102375435+(472+i)+208*k) = shift (scale (-2,-2) k) (Z (472+i)))
    (data : ((List.range 208).all fun i => decide (safe (Z (472+i)))) = true)
    (t : Nat) (ht : 102375907 ≤ t) : safe (Y t) := by
  let i := (t-102375907)%208
  let k := (t-102375907)/208
  have hi : i < 208 := Nat.mod_lt _ (by decide)
  have mem := of_decide_eq_true (List.all_eq_true.mp data _ (List.mem_range.mpr hi))
  have eq : t = 102375435+(472+i)+208*k := by
    have := Nat.mod_add_div (t-102375907) 208
    unfold i k
    omega
  rw [eq,step]
  exact stable _ mem k

theorem later (t : Nat) (ht : 102375907 ≤ t) : safe (X t) :=
  forward moved (translated_block pre) inside t ht

theorem separation_iff (K : Nat) :
    (∀ t, K ≤ t → ∀ u, u ≤ 102375643 → X u ≠ X t) ↔ 102375907 ≤ K := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := twice pre
    exact Nat.le_of_not_lt fun lt => h 102375906 (by omega) 102375590 (by decide) (a.trans b.symm)
  · intro k t ht u hu same
    exact earlier pre u hu (same.symm ▸ later pre t (by omega))

theorem clear_iff {h : Plan (ant band) blank}
    (n : h.N = 102375435) (p : h.p = 208) (K : Nat) : h.Clear K ↔ 102375907 ≤ K := by
  rw [Plan.Clear,n,p]
  change 102375435 < K ∧ (∀ t, K ≤ t → ∀ u, u ≤ 102375643 → X u ≠ X t) ↔ _
  rw [separation_iff pre]
  omega

theorem sharp :
    ∃ h : Plan (ant band) blank, h.N = 102375435 ∧ h.p = 208 ∧ h.v = (-2,-2) ∧
    (∀ K, h.Clear K ↔ 102375907 ≤ K) ∧
    ∀ K, 102375907 ≤ K → h.MinimumVisits K 1 := by
  obtain ⟨h,n,p,v,all⟩ := (Mega56Handoff.row.from_blank (Mega100.Times.entered pre)).visits
  have sharp := clear_iff pre n p
  exact ⟨h,n,p,v,sharp,fun K k => all K ((sharp K).mpr k)⟩

theorem from_cut {t : Nat} (ht : 102375907 ≤ t) :
    let i := (t-102375435)%208
    rank X (X t) (t+horizon 208 (-2,-2)+1) = degree i ∧
    ((∀ u, X u = X t → u = t) ↔ (i = 2 ∨ i = 8 ∨ i = 30 ∨ i = 116)) := by
  obtain ⟨h,n,p,v,ready,_⟩ := sharp pre
  have c := (ready _).mpr ht
  have unique := h.unique_iff c (Nat.le_refl t)
  have count := h.visit_count c (Nat.le_refl t)
  have eq := key_degree pre (t := t) (by omega) n p v
  have i := Nat.mod_lt (t-102375435) (by decide : 0 < 208)
  rw [eq] at unique count
  rw [p,v] at count
  have data := of_decide_eq_true
    (List.all_eq_true.mp Mega100.Times.table_counts _ (List.mem_range.mpr i))
  exact ⟨count,unique.trans data.2.2⟩

end AtlasFrontier.Clear100
