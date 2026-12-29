import Octa.Repack

/-! Split a sparse snapshot check into adjacent horizontal strips.
The comparison checks the entire old frame, including rows outside the
proposed new one. The count covers only nonzero phases in the new frame.
Joining independent kernel checks needs no assumptions about tile alignment. -/
namespace AtlasFrontier.Repack
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- Check every source column in the specified range of offsets from the south. -/
def equalRows (f : Replay.Frame) (a : Snapshot) (g : Replay.Frame) (b : Snapshot)
    (start size : Nat) : Bool :=
  (List.range' start size).all fun j =>
    (List.range f.width).all fun i =>
      let z := (f.west+i, f.south+j)
      decide (read f a.board z = read g b.board z)

/-- Count nonzero physical phases, independent of unused slots or tile keys. -/
def countRows (f : Replay.Frame) (a : Snapshot) (start size : Nat) : Nat :=
  ((List.range' start size).map fun (j : Nat) =>
    (List.range f.width).countP fun (i : Nat) =>
      decide ((decode f a).symbols (f.west+i,f.south+j) ≠ 0)).sum

variable {f g : Replay.Frame} {a b : Snapshot} {start m n c d : Nat}

/-- Adjacency is part of the type, excluding gaps and overlapping reports. -/
theorem joinEq (left : equalRows f a g b start m = true)
    (right : equalRows f a g b (start+m) n = true) :
    equalRows f a g b start (m+n) = true := by
  unfold equalRows at *
  rw [← List.range'_append_1,List.all_append,left,right]
  rfl

theorem joinCount (left : countRows f a start m = c)
    (right : countRows f a (start+m) n = d) :
    countRows f a start (m+n) = c+d := by
  unfold countRows at *
  rw [← List.range'_append_1,List.map_append,List.sum_append,left,right]

/-- The original repack test also checks containment and both pose fields.
Discharge these exactly once, independently of the row granularity. -/
theorem check (pose : Octa.Repack.contains f g ∧ a.cell = b.cell ∧ a.heading = b.heading)
    (rows : equalRows f a g b 0 f.height = true) :
    Octa.Repack.check f a g b = true := by
  unfold equalRows at rows
  rw [← List.range_eq_range'] at rows
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true pose,rows⟩

end AtlasFrontier.Repack
