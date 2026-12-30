import GainSixteen.OneCell

/-! A finite-seed comparison, separate from the blank replay. Both seeds
enter the same highway. At their common entrance time the fields differ
at just one cell and the poses agree. Their earlier comparisons differ. -/
namespace AtlasFrontier.GainSixteen.Seeds
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways.Frontier
open LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def panel : Panel := ⟨-179,90,12,10⟩
def box : Replay.Frame := ⟨-179,90,12,10,3⟩

/-- Use the same phases in the 11 × 10 panel. The extra column has
a different starting head and two preselected digits for each seed. -/
def plant (r : Bool) : Snapshot :=
  let core := broad.cells.foldl (fun b z => put box b z (Ray.anchor.symbols z)) Board.empty
  let marked := put box core (-168,if r then 93 else 95) 1
  ⟨(-168,if r then 95 else 93),if r then .west else .east,put box marked extra (if r then 3 else 0)⟩

def initialState (r : Bool) := decode box (plant r)

/-- This is the entrance panel with explicitly specified exterior values. -/
def arrived (r : Bool) : TurmiteLean.Highways.State :=
  { band.expand start with symbols := fun z =>
      if z = extra then (if r then 4 else 1)
      else if z = (-168,93) ∨ z = (-168,95) then 1 else (band.expand start).symbols z }

theorem entrance (r : Bool) : band.Entry start (arrived r) := by
  refine ⟨by rw [shift_zero]; rfl,rfl,?_⟩
  rintro ⟨u,v⟩ ⟨x,k,flag,eq⟩
  have inside := (exact_mask x).mp flag
  simp only [TurmiteLean.Highways.Frontier.shift,Prod.mk.injEq,band,broad,Panel.Inside] at eq inside
  have away : ¬ ((u,v) = (-168,93) ∨ (u,v) = (-168,95)) := by simp only [Prod.mk.injEq]; omega
  have off : (u,v) ≠ extra := by simp only [ne_eq,extra,Prod.mk.injEq]; omega
  rw [shift_zero]
  simp only [arrived,ite_eq_right off,ite_eq_right away]

theorem difference :
    (arrived true).cell = (arrived false).cell ∧
    (arrived true).heading = (arrived false).heading ∧
    (arrived true).symbols extra = 4 ∧ (arrived false).symbols extra = 1 ∧
    ∀ z, z ≠ extra → (arrived true).symbols z = (arrived false).symbols z := by
  refine ⟨rfl,rfl,by decide +kernel,by decide +kernel,?_⟩
  intro z off
  simp only [arrived,ite_eq_right off]

theorem finite (r : Bool) : Valid (ant band) (initialState r) ∧ Painted (initialState r) := by
  have bounded : (panel.cells.all fun z => decide
      ((initialState r).symbols z < (ant band).turns.length)) = true := by
    cases r <;> decide +kernel
  have empty (z : Cell) (miss : z ∉ panel.cells) : (initialState r).symbols z = 0 := by
    have off : ¬ box.Inside z := fun inside => miss (panel.covers inside)
    simp [initialState,SparseReplay.decode,SparseReplay.read,off]
  refine ⟨?_,panel.cells,empty⟩
  intro z
  by_cases mem : z ∈ panel.cells
  · exact of_decide_eq_true (List.all_eq_true.mp bounded z mem)
  rw [empty z mem]
  decide +kernel

def probe (r : Bool) (k : Nat) := (run box (ant band) k (plant r)).getD initial

theorem checkpoint {r : Bool} (k : Nat)
    (ok : run box (ant band) k (plant r) = some (probe r k)) :
    walk (ant band) (initialState r) k = decode box (probe r k) :=
  (run_sound ok).destination

theorem reaches (r : Bool) :
    walk (ant band) (initialState r) 52 = PowerTransfer.state (arrived r) := by
  rw [checkpoint (r := r) 52 (by cases r <;> decide +kernel)]
  have pose : (probe r 52).cell = (arrived r).cell ∧
      (probe r 52).heading = PowerTransfer.side (arrived r).heading := by
    cases r <;> decide +kernel
  have good : (panel.cells.all fun z => decide
      (read box (probe r 52).board z = (arrived r).symbols z)) = true := by
    cases r <;> decide +kernel
  have board : read box (probe r 52).board = (arrived r).symbols := by
    funext z
    by_cases mem : z ∈ panel.cells
    · exact of_decide_eq_true (List.all_eq_true.mp good z mem)
    have off : ¬ box.Inside z := fun inside => mem (panel.covers inside)
    have outside : ¬ band.frame.Inside z := by
      simp only [band,Panel.Inside,Replay.Frame.Inside,box] at off ⊢
      omega
    have far : z ≠ extra := fun eq => off (eq.symm ▸ (by decide +kernel : box.Inside extra))
    have other : ¬ (z = (-168,93) ∨ z = (-168,95)) := by
      rintro (rfl|rfl) <;> exact off (by decide +kernel)
    simp [SparseReplay.read,off,arrived,far,other,Zone.expand,Zone.raw,outside]
  simp only [SparseReplay.decode,PowerTransfer.state,pose.1,pose.2,board]

/-- The positional comparison at 0 and the heading comparison at 1
both fail for the seed ending at phase 4, and both pass for phase 1.
At 1 the positions align for both. -/
theorem comparisons (r : Bool) :
    let s := initialState r
    (pos (ant band) s 204 = TurmiteInterop.shift band.drift (pos (ant band) s 0) ↔ r = false) ∧
    pos (ant band) s 205 = TurmiteInterop.shift band.drift (pos (ant band) s 1) ∧
    (dir (ant band) s 205 = dir (ant band) s 1 ↔ r = false) := by
  dsimp only [pos,dir]
  rw [checkpoint (r := r) 204 (by cases r <;> decide +kernel),
    checkpoint (r := r) 205 (by cases r <;> decide +kernel),
    checkpoint (r := r) 1 (by cases r <;> decide +kernel)]
  cases r <;> decide +kernel

end AtlasFrontier.GainSixteen.Seeds
