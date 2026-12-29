module

public import Power
public import PowerTransfer.Adapter
@[expose] public section

/-!
The Short study treats blank starts. Here the larger alphabet can carry
any valid initial phases projecting to the smaller tape, at any initial pose.
Only the period transfer needs finite support.
-/
set_option autoImplicit false
namespace PowerTransfer
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory
open TurmiteLean.Highways.Short

variable {w : Word} {k : Nat} {hk : 0 < k} {big small : State}

/-- Projecting the phase modulo the root length always gives a valid root tape. -/
theorem valid_root (h : Projects w.turns.length big small) : Valid w small := by
  intro z
  rw [← h.ink z]
  exact Nat.mod_lt _ (List.length_pos_iff.mpr w.nonempty)

/-- The support of the projection is contained in the given support. -/
theorem painted_root {m : Nat} (h : Projects m big small) (paint : Painted big) :
    Painted small := by
  obtain ⟨cs,hcs⟩ := paint
  exact ⟨cs, fun z hz => by rw [← h.ink z, hcs z hz, Nat.zero_mod]⟩

/-- The projection used in Short.projected commutes with one physical step
from any related pair of states. The larger tape must be in range. -/
theorem project_step (ok : Valid (power w k hk) big)
    (h : Projects w.turns.length big small) :
    Projects w.turns.length (step (power w k hk) big) (step w small) := by
  have idx : big.read % w.turns.length = small.read := by
    unfold State.read
    rw [h.ink, h.cell]
  have inst := read_block w k big.read (ok big.cell)
  rw [idx] at inst
  have len : w.turns.length ∣ (power w k hk).turns.length := by
    change _ ∣ (blocks w k).length
    rw [length_blocks]
    exact Nat.dvd_mul_left _ _
  have letters : (power w k hk).turns[big.read]? = w.turns[small.read]? := inst
  constructor
  · simp only [step, letters, h.cell, h.heading]
  · simp only [step, letters, h.heading]
  · intro z
    simp only [step, h.cell]
    split
    · rw [Nat.mod_mod_of_dvd _ len, ← Nat.mod_add_mod, idx]
    · exact h.ink z

theorem project_walk (ok : Valid (power w k hk) big)
    (h : Projects w.turns.length big small) (t : Nat) :
    Projects w.turns.length (walk (power w k hk) big t) (walk w small t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact project_step (valid_walk ok t) ih

theorem path_eq (ok : Valid (power w k hk) big)
    (h : Projects w.turns.length big small) : pos (power w k hk) big = pos w small :=
  funext fun t => (project_walk ok h t).cell

theorem translates_iff (ok : Valid (power w k hk) big)
    (h : Projects w.turns.length big small) (N p : Nat) (v : Cell) :
    Translates (power w k hk) big N p v ↔ Translates w small N p v := by
  unfold Translates
  rw [path_eq ok h]

/-- The machine with k times as many phases sees exactly the same eventual
translating lags and displacements. The actual read sequences can differ. -/
theorem observed_iff (ok : Valid (power w k hk) big) (paint : Painted big)
    (h : Projects w.turns.length big small) {p : Nat} {v : Cell}
    (hp : 0 < p) (hv : v ≠ (0,0)) :
    observed (power w k hk) big p v ↔ observed w small p v := by
  rw [← transfer ok paint hp hv, ← transfer (valid_root h) (painted_root h paint) hp hv]
  exact exists_congr fun N => translates_iff ok h N p v

theorem lags_eq (ok : Valid (power w k hk) big) (paint : Painted big)
    (h : Projects w.turns.length big small) :
    lags (power w k hk) big = lags w small := by
  rw [← periods ok paint, ← periods (valid_root h) (painted_root h paint)]
  funext p
  simp only [positional, translates_iff ok h]

/-- Least translating periods of the two full machine traces agree. -/
theorem least_iff (ok : Valid (power w k hk) big) (paint : Painted big)
    (h : Projects w.turns.length big small) (p : Nat) :
    TurmiteInterop.LeastLag (lags (power w k hk) big) p ↔
    TurmiteInterop.LeastLag (lags w small) p := by
  rw [lags_eq ok paint h]

end PowerTransfer
