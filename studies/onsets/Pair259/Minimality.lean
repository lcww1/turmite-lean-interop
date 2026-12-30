module

public import Corner
public import Pair259.Case78
public import Pair259.Case82

@[expose] public section


/-! The common obstruction. In both cases the unobserved cell (1,-1)
has phase 1, while its translated copy one period later holds 4. -/
namespace AtlasFrontier.Verified
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

namespace LLLLLLRRRRR

theorem any_rectangle {T q : Nat} {v : Cell} {W : Panel}
    (r : Rectangle band.word T q v W) : 259 ≤ T := by
  refine Rectangle.corner_bound (a := 258) (b := 282) (z := (1,-1))
    (tight := ⟨2,-1,4,7⟩) (w := band.word) (B := 205) (p := 78)
    events_iff At259.certificate ?_ (by decide) ?_ ?_ rfl (by decide) (by decide) r
  · change (track 283).symbols (2,0) ≠ (track 205).symbols (1,-1)
    rw [omitted_corner.2.1,omitted_corner.2.2]
    decide
  · have hx := congrArg Prod.fst forcing_departures.1
    exact hx
  · have hy := congrArg Prod.snd forcing_departures.2
    exact hy

theorem rectangles_iff (T : Nat) :
    (∃ W, Rectangle band.word T 78 (1,1) W) ↔ 259 ≤ T := by
  constructor
  · rintro ⟨_,h⟩
    exact any_rectangle h
  · intro ht
    obtain ⟨W,h,_⟩ := all_rectangles T ht
    exact ⟨W,h⟩

theorem four_onsets :
    (∀ T, Positions T ↔ 194 ≤ T) ∧
    (∀ T, Poses T ↔ 195 ≤ T) ∧
    (∀ T, Events T ↔ 205 ≤ T) ∧
    (∀ T, (∃ W, Rectangle band.word T 78 (1,1) W) ↔ 259 ≤ T) :=
  ⟨positions_iff,poses_iff,events_iff,rectangles_iff⟩

end LLLLLLRRRRR

namespace LLLLLLRLRLR

theorem any_rectangle {T q : Nat} {v : Cell} {W : Panel}
    (r : Rectangle band.word T q v W) : 259 ≤ T := by
  refine Rectangle.corner_bound (a := 258) (b := 290) (z := (1,-1))
    (tight := ⟨2,-1,4,7⟩) (w := band.word) (B := 209) (p := 82)
    events_iff At259.certificate ?_ (by decide) ?_ ?_ rfl (by decide) (by decide) r
  · change (track 291).symbols (2,0) ≠ (track 209).symbols (1,-1)
    rw [omitted_corner.2.1,omitted_corner.2.2]
    decide
  · have hx := congrArg Prod.fst forcing_departures.1
    exact hx
  · have hy := congrArg Prod.snd forcing_departures.2
    exact hy

theorem rectangles_iff (T : Nat) :
    (∃ W, Rectangle band.word T 82 (1,1) W) ↔ 259 ≤ T := by
  constructor
  · rintro ⟨_,h⟩
    exact any_rectangle h
  · intro ht
    obtain ⟨W,h,_⟩ := all_rectangles T ht
    exact ⟨W,h⟩

theorem four_onsets :
    (∀ T, Positions T ↔ 190 ≤ T) ∧
    (∀ T, Poses T ↔ 191 ≤ T) ∧
    (∀ T, Events T ↔ 209 ≤ T) ∧
    (∀ T, (∃ W, Rectangle band.word T 82 (1,1) W) ↔ 259 ≤ T) :=
  ⟨positions_iff,poses_iff,events_iff,rectangles_iff⟩

end LLLLLLRLRLR

end AtlasFrontier.Verified
