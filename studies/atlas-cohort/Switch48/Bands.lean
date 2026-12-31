import Switch48.Frontiers

/-! Split the 76 rows of tiles into intervals without altering Marks.verify.
Only the proof of the Boolean condition is partitioned. -/
namespace AtlasFrontier.SwitchGuard.Survey48
open TurmiteInterop TurmiteInterop.Itinerary.Corner FortyEight
set_option autoImplicit false

def band (m : Marks) (sx sy : Bool) (lo count : Nat) : Bool :=
  (List.range' lo count).all fun y =>
    (List.range 69).all fun x => m.fits sx sy thin at50331648.board x y

theorem bands {m : Marks} {sx sy : Bool}
    (init : m.good sx sy (SparseReplay.decode thin at50331648) = true)
    (u : band m sx sy 0 12 = true) (v : band m sx sy 12 12 = true)
    (w : band m sx sy 24 12 = true) (x : band m sx sy 36 12 = true)
    (y : band m sx sy 48 12 = true) (z : band m sx sy 60 16 = true) :
    m.verify sx sy thin at50331648 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨init,?_⟩
  have split : List.range 76 = List.range' 0 12 ++ List.range' 12 12 ++
      List.range' 24 12 ++ List.range' 36 12 ++ List.range' 48 12 ++ List.range' 60 16 :=
    by decide +kernel
  change ((List.range 76).all fun j =>
    (List.range 69).all fun i => m.fits sx sy thin at50331648.board i j) = true
  rw [split]
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨u,v⟩,w⟩,x⟩,y⟩,z⟩

end AtlasFrontier.SwitchGuard.Survey48
