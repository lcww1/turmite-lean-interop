import GapTypes.Multiples
import GapTypes.Opening

/-! See GAP-TYPES.md for the hypotheses. The first block from blank
is independent of the three conditional rectangle classifications. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

namespace Seven.Opening
open TurmiteInterop TurmiteInterop.SparseReplay

theorem from_blank : walk (ant band) blank 16384 = decode grid at16384 :=
  replay.from_blank.1

theorem remaining : walk (ant band) blank 75970884 =
    walk (ant band) (decode grid at16384) 75954500 := replay.resume 75954500

end Seven.Opening

/-- The triple has no gap, the quadruple has one, larger powers have none. -/
theorem Seven.late (hit : Seven.Arrival 75970884) (extra : Seven.Extra)
    (i m : Nat) (hm : 3 ≤ m) :
    Good Seven.band.word (75970884+i) (404*m) (scale Seven.band.drift m) ↔
      (m = 3 ∧ 4038 ≤ i) ∨ (m = 4 ∧ 4038 ≤ i ∧ i < 4082) ∨ 4440 ≤ i := by
  rw [Seven.multiples hit extra i m (by omega)]
  simp [Diagonal.accepts,Seven.bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

/-- After two unequal gaps, two short gaps and three gaps, the fourth
and all larger powers have the same uninterrupted schedule. -/
theorem Unequal.late (hit : Unequal.Arrival 24184077) (extra : Unequal.Extra)
    (i m : Nat) (hm : 4 ≤ m) :
    Good Unequal.band.word (24184077+i) (928*m) (scale Unequal.band.drift m) ↔
      6437 ≤ i := by
  rw [Unequal.multiples hit extra i m (by omega)]
  simp [Diagonal.accepts,Unequal.bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

/-- After 32 consecutive multipliers without a gap, interruptions
return at multipliers 40 and 41. All higher multipliers agree. -/
theorem Four.late (hit : Four.Arrival 43314596) (extra : Four.Extra)
    (i m : Nat) (hm : 8 ≤ m) :
    Good Four.band.word (43314596+i) (310*m) (scale Four.band.drift m) ↔
      (m ≤ 39 ∧ 4340 ≤ i) ∨
      (m = 40 ∧ 4340 ≤ i ∧ (i < 4494 ∨ 4648 ≤ i)) ∨
      (m = 41 ∧ ((4652 ≤ i ∧ i < 4804) ∨ (4960 ≤ i ∧ i < 5232))) ∨ 5268 ≤ i := by
  rw [Four.multiples hit extra i m (by omega)]
  simp [Diagonal.accepts,Four.bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

end AtlasFrontier.LastFailure
