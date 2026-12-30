module

public import Frontier.Replay

@[expose] public section


/-! Compare two verified segments of the blank trajectory. A small finite
discrepancy table describes *all* failures of the read comparison in a
requested interval of matching poses. -/

namespace AtlasFrontier.Comparison
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false

/-- Lags are measured in physical steps. Both symbols are pre-write phases. -/
def mismatch (old later : Nat) : Option (Nat × Nat) :=
  if old = later then none else some (old,later)

def check (b : Zone) (grid : Frame) (a c : Snapshot) (T len : Nat)
    (expected : Nat → Option (Nat × Nat)) : Bool :=
  (List.range len).all fun i =>
    match grid.run (ant b) i a, grid.run (ant b) i c with
    | some x, some y =>
      decide (y.cell = shift b.drift 1 x.cell ∧ y.heading = x.heading ∧
        mismatch (grid.decode x).read (grid.decode y).read = expected (T+i))
    | _, _ => false

variable {b : Zone} {grid : Frame} {a c : Snapshot} {T p len : Nat}

theorem state_at
    (seg : grid.Segment (ant b) initial a T) :
    (orbit b.word T).cell = a.cell ∧ PowerTransfer.side (orbit b.word T).heading = a.heading ∧
    (orbit b.word T).symbols = grid.read a.board := by
  have endpt := seg.from_blank.1
  change TurmiteInterop.walk (PowerTransfer.word b.word) (PowerTransfer.state blank) T = _ at endpt
  rw [PowerTransfer.walk_eq,Memory.walk_blank] at endpt
  exact ⟨congrArg TurmiteInterop.State.cell endpt,congrArg TurmiteInterop.State.heading endpt,
    congrArg TurmiteInterop.State.symbols endpt⟩

private theorem side_inj {x y : TurmiteLean.Side}
    (e : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

/-- One verified paired replay checks a whole interval, including any
isolated mismatches. Failure to decode either checkpoint rejects the test. -/
theorem sound {expected : Nat → Option (Nat × Nat)}
    (early : grid.Segment (ant b) initial a T)
    (late : grid.Segment (ant b) initial c (T+p))
    (ok : check b grid a c T len expected = true)
    (t : Nat) (lo : T ≤ t) (hi : t < T+len) :
    (orbit b.word (t+p)).cell = shift b.drift 1 (orbit b.word t).cell ∧
    (orbit b.word (t+p)).heading = (orbit b.word t).heading ∧
    mismatch (orbit b.word t).read (orbit b.word (t+p)).read = expected t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have pair := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  cases ha : grid.run (ant b) i a <;> cases hc : grid.run (ant b) i c <;>
    simp [ha,hc] at pair
  obtain ⟨x,h,r⟩ := state_at (early.append (Frame.run_sound ha))
  obtain ⟨y,k,s⟩ := state_at (late.append (Frame.run_sound hc))
  rw [Nat.add_right_comm T i p]
  refine ⟨by rw [x,y]; exact pair.1, side_inj (by rw [h,k]; exact pair.2.1),?_⟩
  unfold State.read
  rw [x,y,r,s]
  exact pair.2.2

end AtlasFrontier.Comparison
