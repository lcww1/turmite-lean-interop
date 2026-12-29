import TurmiteInterop.SparseReplay

/-! A finite comparison for a smaller snapshot whose tile boundaries
may shift. It certifies the endpoint even when the earlier path leaves
the smaller frame. It makes no claim about bounds on that earlier path. -/
namespace AtlasFrontier.Octa.Repack
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def contains (f g : Replay.Frame) : Prop :=
  f.west ≤ g.west ∧ g.west+g.width ≤ f.west+f.width ∧
  f.south ≤ g.south ∧ g.south+g.height ≤ f.south+f.height

instance (f g : Replay.Frame) : Decidable (contains f g) := by
  unfold contains
  infer_instance

def check (f : Replay.Frame) (a : Snapshot) (g : Replay.Frame) (b : Snapshot) : Bool :=
  decide (contains f g ∧ a.cell = b.cell ∧ a.heading = b.heading) &&
  (List.range f.height).all fun j =>
    (List.range f.width).all fun i =>
      let z := (f.west+i, f.south+j)
      decide (read f a.board z = read g b.board z)

theorem decode_eq {f g : Replay.Frame} {a b : Snapshot} (h : check f a g b = true) :
    decode f a = decode g b := by
  obtain ⟨ok,table⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨region,cell,heading⟩ := of_decide_eq_true ok
  unfold contains at region
  have same (z : Cell) : read f a.board z = read g b.board z := by
    by_cases hin : f.Inside z
    · unfold Replay.Frame.Inside at hin
      let i := (z.1 - f.west).toNat
      let j := (z.2 - f.south).toNat
      have row := List.all_eq_true.mp table j (List.mem_range.mpr (by unfold j; omega))
      have digits := of_decide_eq_true (List.all_eq_true.mp row i
        (List.mem_range.mpr (by unfold i; omega)))
      have loc : z = (f.west+i, f.south+j) := by
        unfold i j
        ext <;> simp <;> omega
      rwa [loc]
    · have outside : ¬ g.Inside z := by
        unfold Replay.Frame.Inside at *
        omega
      simp [SparseReplay.read,hin,outside]
  unfold SparseReplay.decode
  rw [cell,heading,funext same]

end AtlasFrontier.Octa.Repack
