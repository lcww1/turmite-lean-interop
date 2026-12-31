import ShortMillion.LLLRLLLLRLRLRLL

/-! A fixed hull need not have a common departure on every face.
Here the north and south faces each force a split in a different run. -/
namespace AtlasFrontier.ShortMillion.LLLRLLLLRLRLRLL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

private def two := path ++ path.map (shift band.drift 1)

private theorem walk : Path band.word 938563 (2356+2356) two :=
  traced.twice proved.events

private theorem spanning (lo cut stop : Nat) (box : Panel)
    (a : Profile.check ⟨lo,cut,box⟩ broad 2356 two = true)
    (b : Profile.check ⟨cut,stop,box⟩ broad 2356 two = true) :
    ∀ i, lo ≤ i → i < stop → Hull band.word (938563+i) 2356 box := by
  intro i left right
  by_cases before : i < cut
  · exact ((Profile.sound walk a).2.2 i left before).1
  exact ((Profile.sound walk b).2.2 i (Nat.le_of_not_lt before) right).1

private theorem missing (lo hi : Nat) (y : Int)
    (bound : hi ≤ 2356+2356)
    (checked : ((slice two lo hi).all fun z => decide (z.2 ≠ y)) = true) :
    ∀ i, lo ≤ i → i < hi → (orbit band.word (938563+i)).cell.2 ≠ y := by
  intro i left right
  have sz : i < two.length := by rw [walk.1]; omega
  have mem : (orbit band.word (938563+i)).cell ∈ slice two lo hi :=
    slice_mem.mpr ⟨i,sz,left,right,walk.2 i sz⟩
  exact of_decide_eq_true (List.all_eq_true.mp checked _ mem)

/-- The north face is y = 86 in every window. No departure common
to the whole run, at offsets 1,682 through 3,304, reaches that face. -/
theorem north :
    (∀ i, 949 ≤ i → i < 1683 → Hull band.word (938563+i) 2356 ⟨20,64,27,23⟩) ∧
    (∀ i, 1682 ≤ i → i < 3305 → (orbit band.word (938563+i)).cell.2 ≠ 86) :=
  ⟨spanning _ 1475 _ _ (by decide +kernel) (by decide +kernel),
    missing _ _ _ (by decide) (by decide +kernel)⟩

/-- The same obstruction occurs on the south face at y = 64. -/
theorem south :
    (∀ i, 2090 ≤ i → i < 2356 → Hull band.word (938563+i) 2356 ⟨23,64,27,23⟩) ∧
    (∀ i, 2355 ≤ i → i < 4446 → (orbit band.word (938563+i)).cell.2 ≠ 64) :=
  ⟨spanning _ 2171 _ _ (by decide +kernel) (by decide +kernel),
    missing _ _ _ (by decide) (by decide +kernel)⟩

theorem intervals : claim.boxes = 24 ∧ plan.length = 26 := by decide +kernel

end AtlasFrontier.ShortMillion.LLLRLLLLRLRLRLL
