import SwitchGuard.Sector
import SwitchGuard.NoWest
import Opposite.SwitchCorners

/-! Two consecutive sites receive two visits each, one circuit apart.
Both become stationary northeast corner obstructions on the translating tail. -/
namespace AtlasFrontier.SwitchGuard.Landing
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary
open TurmiteLean.Highways (orbit)
open LastFailure.Switch
open AtlasFrontier.SwitchGuard.Approach (keep mask avoid at61587456 at62357120)
open LastFailure.Switch.Approach (sector)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def wide (z : Cell) := 542 ≤ z.1 ∧ z.2 ≤ 302
instance (z : Cell) : Decidable (wide z) := by unfold wide; infer_instance
def west : Cell := (542,302)
def east : Cell := (543,302)
def X := pos word blank
def projected := decode grid at62357120
def applied (z : Cell) := region keep grid z ∨ sector z
instance (z : Cell) : Decidable (applied z) := by unfold applied region; infer_instance

theorem closed : Corner.Closed true false wide := by
  intro z hz y hx hy
  simp only [Corner.orient,wide,ite_true,Bool.false_eq_true,ite_false] at *
  omega

/-- The mask covers all 848 sites in the adjacent column. -/
theorem column (y : Int) (lo : -545 ≤ y) (hi : y ≤ 302) :
    region keep grid (542,y) ∧ (decode grid at61587456).symbols (542,y) = 0 := by
  have ok : ((List.range 848).all fun i =>
      let z : Cell := (542, (i : Int) - 545)
      decide (grid.Inside z ∧ keep z = true ∧ (decode grid at61587456).symbols z = 0)) = true := by decide +kernel
  have r := of_decide_eq_true (List.all_eq_true.mp ok (y+545).toNat (List.mem_range.mpr (by omega)))
  rw [show ((y+545).toNat : Int) - 545 = y by omega] at r
  exact ⟨⟨r.1,r.2.1⟩,r.2.2⟩

def touch (i : Nat) (z : Cell) :=
  (z = west ↔ i = 8 ∨ i = 12) ∧ (z = east ↔ i = 9 ∨ i = 13) ∧
    (wide z ↔ z = west ∨ z = east)
instance (i : Nat) (z : Cell) : Decidable (touch i z) := by unfold touch; infer_instance

theorem local_trace (i : Nat) (hi : i < 72) :
    applied (pos word projected i) ∧ touch i (pos word projected i) := by
  have ok : ((List.range 72).all fun j =>
      let z := pos word projected j
      decide (applied z ∧ touch j z)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

abbrev Strict := Guarded avoid grid word at61587456 at62357120 769664
theorem forget (late : Strict) : Late :=
  late.weaken (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)

def Ready (t : Nat) :=
  (∀ i, i < t → permit (X i) = true) ∧ Input (walk word blank t)

/-- The reduced input is enough for the late replay. The only additional
condition below the frame is needed to exclude *earlier* western visits. -/
def Floor (t : Nat) :=
  ∀ y : Int, y < -545 → (walk word blank t).symbols (542,y) = 0

variable (late : Strict) {t : Nat} (ready : Ready t)

theorem off (z : Cell) (bad : sector z) : permit z = false := by
  simp only [permit,sector,decide_eq_false_iff_not] at *
  omega

include ready in
theorem prior (floor : Floor t) (i : Nat) (hi : i < t) : ¬wide (X i) := by
  have endpt : ¬wide (X t) := by
    unfold X pos
    rw [← ready.2.cell]
    decide +kernel
  refine closed.untouched mixed (by decide) endpt ?_ i hi
  rintro ⟨x,y⟩ h
  by_cases hsec : sector (x,y)
  · exact GuardedReplay.untouched (show ∀ j, j < t → permit (pos word blank j) = true
        from ready.1) (off _ hsec)
  simp only [wide,sector] at h hsec
  obtain rfl : x = 542 := by omega
  by_cases down : y < -545
  · exact floor y down
  obtain ⟨ok,zero⟩ := column y (by omega) h.2
  exact (ready.2.field _ ok).symm.trans zero

include ready late

theorem away (i : Nat) (lo : t ≤ i) (hi : i < t+769664) :
    ¬sector (X i) ∧ X i ≠ west := by
  have h : Agree (region avoid grid) (decode grid at61587456) (walk word blank t) :=
    ⟨ready.2.cell,ready.2.heading,fun z hz =>
      ready.2.field _ ⟨hz.1,(Bool.and_eq_true_iff.mp hz.2).1⟩⟩
  have ok := (late.transfer h).2 (i-t) (by omega)
  rw [pos,join,show t+(i-t)=i by omega] at ok
  have parts := Bool.and_eq_true_iff.mp ok.2
  have allowed := (Bool.and_eq_true_iff.mp parts.1).1
  exact ⟨fun hs => Bool.noConfusion (allowed.symm.trans (off _ hs)),of_decide_eq_true parts.2⟩

theorem earlier (i : Nat) (hi : i < t+769664) : ¬sector (X i) := by
  by_cases lt : i < t
  · intro h
    exact Bool.noConfusion ((ready.1 _ lt).symm.trans (off _ h))
  exact (away late ready i (by omega) hi).1

theorem matched : Agree applied projected (walk word blank (t+769664)) := by
  have last := ((forget late).transfer ready.2).1
  rw [join] at last
  refine ⟨last.cell,last.heading,?_⟩
  rintro z (ok | hz)
  · exact last.field z ok
  have good (i : Nat) (hi : i < t+769664) : permit (pos word blank i) = true := by
    have e := earlier late ready i hi
    simp only [X,sector,permit,decide_eq_true_eq] at *
    omega
  exact (clean (b:=at62357120) (by decide +kernel) z hz).trans
    (GuardedReplay.untouched good (off _ hz)).symm

theorem approach (i : Nat) (hi : i < 72) : touch i (X (t+769664+i)) := by
  have h := (matched late ready).walk (n:=i) (w:=word) (fun j hj =>
    (local_trace j (by omega)).1)
  have eq := h.cell
  rw [join] at eq
  unfold X pos
  rw [← eq]
  exact (local_trace i hi).2

set_option maxHeartbeats 1500000
theorem frozen {z : Cell} (idle : upper.idle z) (i : Nat) (hi : t+769664+72 ≤ i) :
    X i ≠ z := by
  have h := enter (forget late) t ready.1 ready.2
  have safe := (sides h).first.never i hi
  have eq : walk word blank i = PowerTransfer.state (orbit band.word i) := by
    rw [← TurmiteLean.Highways.Memory.walk_blank]
    exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank i
  rw [X,pos,eq]
  intro e
  change (orbit band.word i).cell = z at e
  rw [e] at safe
  exact safe idle

theorem east_only (i : Nat) :
    X i = east ↔ i = t+769664+9 ∨ i = t+769664+13 := by
  by_cases lo : i < t+769664
  · exact iff_of_false (fun e => earlier late ready i lo (by rw [e]; decide)) (by omega)
  by_cases hi : i < t+769664+72
  · have h := (approach late ready (i-(t+769664)) (by omega)).2.1
    rw [show t+769664+(i-(t+769664)) = i by omega] at h
    rw [h]; omega
  exact iff_of_false (frozen late ready (by decide) i (by omega)) (by omega)

theorem sector_only (i : Nat) (hi : i < t+769664+72) :
    sector (X i) ↔ i = t+769664+9 ∨ i = t+769664+13 := by
  by_cases lo : i < t+769664
  · exact iff_of_false (earlier late ready i lo) (by omega)
  have h := (approach late ready (i-(t+769664)) (by omega)).2.2
  rw [show t+769664+(i-(t+769664)) = i by omega] at h
  rw [← east_only late ready]
  constructor
  · intro hz
    apply (h.mp (by unfold sector at hz; unfold wide; omega)).resolve_left
    intro e
    rw [e] at hz
    exact (by decide : ¬sector west) hz
  intro e
  rw [e]; decide

theorem west_only (floor : Floor t) (i : Nat) :
    X i = west ↔ i = t+769664+8 ∨ i = t+769664+12 := by
  by_cases lo : i < t
  · exact iff_of_false (fun e => prior ready floor i lo (by rw [e]; decide)) (by omega)
  by_cases lt : i < t+769664
  · exact iff_of_false (away late ready i (by omega) lt).2 (by omega)
  by_cases hi : i < t+769664+72
  · have h := (approach late ready (i-(t+769664)) (by omega)).1
    rw [show t+769664+(i-(t+769664)) = i by omega] at h
    rw [h]; omega
  exact iff_of_false (frozen late ready (by decide) i (by omega)) (by omega)

theorem corners (i : Nat) (win : 8 ≤ i ∧ i < 122) :
    upper.AtCorner band.word (t+769664+72+i) 124 (if i < 38 then west else east) 2 := by
  have h := enter (forget late) t ready.1 ready.2
  split
  · exact (northeast h (row:=⟨1,8,38,(542,302),2⟩) (m:=1) (i:=i) (by simp [ne])
      ⟨rfl,win.1,by assumption⟩).1
  · exact (northeast h (row:=⟨1,38,122,(543,302),2⟩) (m:=1) (i:=i) (by simp [ne])
      ⟨rfl,by change 38 ≤ i; omega,win.2⟩).1
end AtlasFrontier.SwitchGuard.Landing
