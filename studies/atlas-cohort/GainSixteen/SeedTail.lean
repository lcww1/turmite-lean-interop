import GainSixteen.Seeds
import TurmiteInterop.GroupedVisits

/-! Fixed period and onset classifications for both finite seeds. -/
namespace AtlasFrontier.GainSixteen.Seeds
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways.Frontier
open LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def origin (r : Bool) : TurmiteLean.Highways.State :=
  ⟨(plant r).cell, if r then .west else .east, (initialState r).symbols⟩

theorem origin_eq (r : Bool) : PowerTransfer.state (origin r) = initialState r := by
  cases r <;> rfl

theorem step_at (r : Bool) (t : Nat) :
    walk (ant band) (initialState r) t = PowerTransfer.state (runFrom band.word (origin r) t) := by
  induction t with
  | zero => exact (origin_eq r).symm
  | succ k ih => rw [walk,ih,PowerTransfer.step_eq]; rfl

private theorem injective {x y : TurmiteLean.Highways.State}
    (eq : PowerTransfer.state x = PowerTransfer.state y) : x = y := by
  cases x with
  | mk u hu su =>
    cases y with
    | mk v hv sv =>
      simp only [PowerTransfer.state,State.mk.injEq] at eq
      obtain ⟨rfl,h,rfl⟩ := eq
      cases hu <;> cases hv <;> first | rfl | contradiction

theorem hit (r : Bool) : band.Entry start (runFrom band.word (origin r) 52) := by
  rw [injective ((step_at r 52).symm.trans (reaches r))]
  exact entrance r

/-- A smaller active mask closes under translation within the panel.
The earlier reverse calculation used the full panel. -/
def narrow : Zone := { band with mask := 0x3f8ff3feffdffbfffffff87e078 }

theorem restrict_entry {s : TurmiteLean.Highways.State} (h : band.Entry start s) :
    narrow.Entry start s := by
  refine ⟨h.cell,h.heading,?_⟩
  rintro z ⟨x,k,active,eq⟩
  exact h.field z ⟨x,k,(exact_mask x).mpr active.1,eq⟩

theorem evidence : Evidence band start finish 204 1 true := by
  have ok : narrow.replay 204 start = some finish := by decide +kernel
  exact ⟨fun s h => Zone.certify (Zone.leg ok) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (restrict_entry h),
    by decide +kernel, by decide +kernel,
    Itinerary.Grouped.sound (key := (0,-86)) (by decide +kernel), by decide +kernel⟩

/-- Every future reading is the same for the two entrance states.
The omitted cells can differ indefinitely. -/
theorem common_future (n : Nat) :
    (runFrom band.word (arrived true) n).observe =
    (runFrom band.word (arrived false) n).observe := by
  have leg : narrow.Leg start finish 204 := Zone.leg (by decide +kernel)
  let j := n%204
  let k := n/204
  have lt : j < 204 := Nat.mod_lt _ (by decide)
  have at_phase (r : Bool) : (runFrom band.word (arrived r) j).observe =
      (runFrom narrow.word (narrow.expand start) j).observe := by
    have h := walk_matches narrow.word (restrict_entry (entrance r)) j
      (fun i hi => leg.zone i (by omega))
    have eq := matches_observe h (leg.zone j lt)
    simp only [translate,shift_zero,TurmiteLean.Highways.State.observe] at eq
    exact eq
  have copies (r : Bool) : (runFrom band.word (arrived r) n).observe =
      translate band.drift k (runFrom narrow.word (narrow.expand start) j).observe := by
    have h := (evidence.continuation _ (entrance r)).2.2 k j lt
    rw [show 204*k+j = n from Nat.div_add_mod n 204,at_phase] at h
    exact h
  exact (copies true).trans (copies false).symm

/-- At time 2 both runs agree on the whole panel with the source used
for the blank conditional proof. -/
theorem panel_match (r : Bool) :
    LocalReplay.Match Ray.anchor (walk (ant band) (initialState r) 2) broad.cells (0,0) := by
  rw [checkpoint (r := r) 2 (by cases r <;> decide +kernel)]
  refine ⟨by cases r <;> decide +kernel,by cases r <;> decide +kernel,?_⟩
  have h : (broad.cells.all fun z => decide
      ((decode box (probe r 2)).symbols (TurmiteInterop.shift (0,0) z) =
        Ray.anchor.symbols z)) = true := by cases r <;> decide +kernel
  exact fun z mem => of_decide_eq_true (List.all_eq_true.mp h z mem)

theorem classification (r : Bool) : Classified band (initialState r) 52 204 1 true := by
  have valid := finite r
  rw [← origin_eq] at valid ⊢
  exact evidence.classify valid.1 valid.2 (hit r)

private theorem after_two (r : Bool) (j : Nat) :
    walk (ant band) (initialState r) (2+j) =
    walk (ant band) (walk (ant band) (initialState r) 2) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (step (ant band)) ih

attribute [local irreducible] runFrom walk

/-- From move 2 on, even the phases read by the ants coincide, despite
the different phases that remain stored immediately east of the panel. -/
theorem same_readings (i : Nat) (late : 2 ≤ i) :
    let w := ant band
    let a := initialState true
    let b := initialState false
    pos w a i = pos w b i ∧ dir w a i = dir w b i ∧ old w a i = old w b i := by
  dsimp only [pos,dir,old]
  by_cases early : i < 52
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [after_two,after_two]
    have h₁ := Ray.reference.observation (panel_match true) (by omega : j < 254)
    have h₂ := Ray.reference.observation (panel_match false) (by omega : j < 254)
    exact ⟨h₁.1.trans h₂.1.symm,h₁.2.1.trans h₂.2.1.symm,h₁.2.2.trans h₂.2.2.symm⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  have at_time (r : Bool) : runFrom band.word (origin r) (52+j) = runFrom band.word (arrived r) j :=
    by rw [← run_add,injective ((step_at r 52).symm.trans (reaches r))]
  rw [step_at,step_at,at_time,at_time]
  have h := common_future j
  exact ⟨congrArg TurmiteLean.Highways.Reading.cell h,congrArg PowerTransfer.side
    (congrArg TurmiteLean.Highways.Reading.heading h),congrArg TurmiteLean.Highways.Reading.symbol h⟩

theorem periodic (r : Bool) : Repeats (ant band) (initialState r) 52 204 band.drift := by
  intro t le
  refine ⟨(classification r).translates t le,?_⟩
  let j := (t-52)%204
  let k := (t-52)/204
  have copies (l : Nat) :
      (runFrom band.word (origin r) (52+(204*l+j))).observe =
      translate band.drift l (runFrom band.word (origin r) (52+j)).observe := by
    rw [← run_add _ _ 52 _,← run_add _ _ 52 j]
    exact (evidence.continuation _ (hit r)).2.2 l j (Nat.mod_lt _ (by decide))
  have split : t = 52+(204*k+j) := by unfold k j; omega
  have h₁ := copies k
  have h₂ := copies (k+1)
  rw [← split] at h₁
  rw [show 52+(204*(k+1)+j)=t+204 by omega] at h₂
  rw [dir,dir,old,old,step_at,step_at]
  exact ⟨congrArg PowerTransfer.side
    ((congrArg TurmiteLean.Highways.Reading.heading h₂).trans
     (congrArg TurmiteLean.Highways.Reading.heading h₁).symm),
    (congrArg TurmiteLean.Highways.Reading.symbol h₂).trans
     (congrArg TurmiteLean.Highways.Reading.symbol h₁).symm⟩

end AtlasFrontier.GainSixteen.Seeds
