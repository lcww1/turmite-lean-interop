import Opposite.SwitchBoundary

/-! A 72-move approach to the conditional corner switch.
The earlier checkpoint needs only 154 phases and a virgin quadrant.
The proof does not posit the full tape on the rest of the plane. -/
namespace AtlasFrontier.LastFailure.Switch.Approach
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
attribute [local irreducible] orbit

def box : Zone := ⟨⟨536,283,8,26⟩,0x60f6ffefcfffffefefefefefefefefefefefefefefefefefefe,band.word,(0,0)⟩
def initial : Packed := ⟨(542,306),.south,0x8080000000000080a0e0b00070b00080e0c0904070908080c0b0007040506060a00000301010203080a0a0000000001060c090000000003080b00000000000304050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030202010100000307050504040000010407060606000001040607060600⟩
def final : Packed := (box.replay 72 initial).getD initial

def sector (z : Cell) := 543 ≤ z.1 ∧ z.2 ≤ 302
instance (z : Cell) : Decidable (sector z) := by unfold sector; infer_instance

def sample := box.frame.cells.filter fun z => decide (box.flag z ∧ ¬ sector z)

theorem size : sample.length = 154 ∧ sample.Nodup := by decide +kernel

/-- Check only the pose and the finite sample. The guard on earlier
departures is a separate assumption in `enter`. -/
def Snapshot (t : Nat) :=
  Matches (· ∈ sample) box.drift 0 (orbit band.word t) (box.expand initial)

theorem replayed : box.Leg initial final 72 :=
  Zone.leg (by decide +kernel)

private theorem unmarked (z : Cell) (hz : sector z) :
    (box.expand initial).symbols z = 0 := by
  by_cases inside : box.frame.Inside z
  · have ok : (box.frame.cells.all fun u => decide
        (sector u → (box.expand initial).symbols u = 0)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok z (box.frame.covers inside)) hz
  simp [Zone.expand,Zone.raw,inside]

private theorem project (z : Cell) (hz : Need z) :
    (box.flag z ∨ sector z) ∧
      (box.expand final).symbols z = (band.expand start).symbols z := by
  by_cases inside : box.frame.Inside z
  · have ok : (box.frame.cells.all fun u => decide
        ((band.frame.Inside u ∨ sector u) → (box.flag u ∨ sector u) ∧
          (box.expand final).symbols u = (band.expand start).symbols u)) = true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok z (box.frame.covers inside)) hz
  have outside : ¬band.frame.Inside z := by
    simp only [box,band,Panel.Inside] at *
    omega
  exact ⟨Or.inr (hz.resolve_left outside), by simp [Zone.expand,Zone.raw,inside,outside]⟩

private theorem virgin (t : Nat) (guard : ∀ i, i < t → ¬sector (orbit band.word i).cell)
    (z : Cell) (hz : sector z) : (orbit band.word t).symbols z = 0 := by
  induction t with
  | zero => rw [orbit]; rfl
  | succ t ih =>
    have miss : z ≠ (orbit band.word t).cell := fun eq => guard t (by omega) (eq ▸ hz)
    rw [orbit,step]
    simp only [miss,ite_false,ih (fun i hi => guard i (by omega))]

/-- Sufficient checkpoint at any time. The proposed numerical instance
is t = 62,357,120. Neither premise is inferred from numerical data. -/
theorem enter {t : Nat} (hit : Snapshot t)
    (guard : ∀ i, i < t → ¬sector (orbit band.word i).cell) : Entrance (t+72) := by
  have matched : Matches (fun z => box.flag z ∨ sector z) box.drift 0
      (orbit band.word t) (box.expand initial) := by
    refine ⟨hit.cell,hit.heading,?_⟩
    intro z mem
    by_cases sec : sector z
    · rw [shift_zero,virgin t guard z sec,unmarked z sec]
    have flag := mem.resolve_right sec
    exact hit.field z (List.mem_filter.mpr ⟨box.frame.covers flag.1,decide_eq_true ⟨flag,sec⟩⟩)
  have stop := walk_matches box.word matched 72 (by
    intro i hi
    obtain ⟨z,k,flag,e⟩ := replayed.zone i hi
    rw [e, show shift box.drift k z = z by simp [box,shift]]
    exact Or.inl flag)
  rw [replayed.destination,show box.word = band.word from rfl,run_orbit] at stop
  refine ⟨by simpa only [shift_zero] using stop.cell.trans (by decide +kernel :
    shift box.drift 0 (box.expand final).cell = shift band.drift 0 (band.expand start).cell),
    stop.heading.trans (by decide +kernel),?_⟩
  intro z hz
  obtain ⟨mem,same⟩ := project z hz
  simpa only [shift_zero] using (stop.field z mem).trans same

end AtlasFrontier.LastFailure.Switch.Approach
