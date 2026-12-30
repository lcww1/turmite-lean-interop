import TurmiteInterop.SparseReplay

/-! Convert a tiled blank prefix to a dense checkpoint in the same frame.
The switch checks all phases, including zeroes. It retains the bound on
every departure as well as the exact ending position and heading. -/
namespace AtlasFrontier.WrapCases
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def rowsEqual (f : Replay.Frame) (a : Snapshot) (b : Replay.Snapshot)
    (j n : Nat) : Bool :=
  (List.range' j n).all fun y =>
    (List.range f.width).all fun x =>
      let z := (f.west+x, f.south+y)
      decide (read f a.board z = f.read b.board z)

variable {f : Replay.Frame} {a : Snapshot} {b : Replay.Snapshot}
    {j n m : Nat}

theorem joinRows (l : rowsEqual f a b j m = true)
    (r : rowsEqual f a b (j+m) n = true) : rowsEqual f a b j (m+n) = true := by
  unfold rowsEqual at *
  rw [← List.range'_append_1,List.all_append,l,r]
  rfl

theorem decode_dense (pose : a.cell = b.cell ∧ a.heading = b.heading)
    (table : rowsEqual f a b 0 f.height = true) :
    decode f a = f.decode b := by
  unfold rowsEqual at table
  rw [← List.range_eq_range'] at table
  have same (z : Cell) : read f a.board z = f.read b.board z := by
    by_cases inside : f.Inside z
    · unfold Replay.Frame.Inside at inside
      let i := (z.1 - f.west).toNat
      let k := (z.2 - f.south).toNat
      have row := List.all_eq_true.mp table k (List.mem_range.mpr (by unfold k; omega))
      have digits := of_decide_eq_true (List.all_eq_true.mp row i
        (List.mem_range.mpr (by unfold i; omega)))
      have loc : z = (f.west+i, f.south+k) := by
        unfold i k
        ext <;> simp <;> omega
      rwa [loc]
    · simp [SparseReplay.read, Replay.Frame.read, inside]
  unfold SparseReplay.decode Replay.Frame.decode
  rw [pose.1,pose.2,funext same]

theorem dense {w : Word} (walk : Segment f w initial a n)
    (same : decode f a = f.decode b) :
    f.Segment w Replay.initial b n := by
  obtain ⟨endpt,bounds⟩ := walk.from_blank
  constructor
  · rw [Replay.Frame.start,endpt,same]
  · rw [Replay.Frame.start]; exact bounds

end AtlasFrontier.WrapCases
