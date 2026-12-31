import Sweep48.Changes
import Sweep48.Trail
import Sweep48.BoundOld
import Sweep48.BoundSE
import Sweep48.BoundSW
import Sweep48.BoundNE
import Sweep48.BoundNW
import Sweep48.BoundNew

/-! Interpolate at most six pairs of endpoints. Only the southeast
corner needs a final series of individual updates. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
attribute [local irreducible] walk

structure Inputs : Prop where
  first : walk word blank 50352128 = decode thin FortyNine.at50352128
  second : walk word blank 51666944 = decode thin LastEast.at51666944
  last : walk word blank 52329472 = decode thin LastEast.at52329472

private theorem advance {a b : Snapshot} {t n : Nat}
    (first : walk word blank t = decode thin a) (next : Segment thin word a b n) :
    walk word blank (t+n) = decode thin b := by
  rw [← join,first,next.destination]

private theorem span {a b : Snapshot} {t u : Nat} {xs : List Cell} {sx sy : Bool}
    (first : walk word blank t = decode thin a)
    (last : walk word blank u = decode thin b)
    (seen : Boundary.lower xs sx sy (decode thin a) = true)
    (cover : Boundary.upper xs sx sy thin b = true)
    (s : Nat) (lo : t ≤ s) (hi : s ≤ u) : Boundary sx sy (Reached word s) xs :=
  Boundary.interval ⟨3,by decide,by decide⟩ (by rw [first]; exact seen) last cover s lo hi

theorem interpolate (p : Inputs) (t : Nat) (lo : 50352142 ≤ t) (hi : t < 52330140) (sx sy : Bool) :
    Boundary sx sy (Reached word t) (sites t sx sy) := by
  have a : walk word blank 50352142 = decode thin at50352142 := advance p.first to50352142
  have b : walk word blank 50352143 = decode thin at50352143 := advance a to50352143
  have c : walk word blank 51667422 = decode thin at51667422 := advance p.second to51667422
  have d : walk word blank 51667423 = decode thin at51667423 := advance c to51667423
  have e : walk word blank 52330091 = decode thin at52330091 := advance p.last to52330091
  have f : walk word blank 52330139 = decode thin at52330139 := advance e to52330139
  cases sx <;> cases sy
  · exact span a f startSW endSW t lo (by omega)
  · simp only [sites,west]
    split
    · exact span a c startNW endNW t lo (by omega)
    · exact span d f startNew endNew t (by omega) (by omega)
  · by_cases one : t = 50352142
    · subst t
      exact span a a startOld endOld _ lo lo
    by_cases early : t ≤ 52330091
    · rw [sites,east,ite_eq_right one,ite_eq_left (by omega)]
      exact span b e startSE endSE _ (by omega) early
    have v := trail e (span b e startSE endSE _ (by decide) (Nat.le_refl _))
      (t-52330091) (by omega)
    rw [show 52330091+(t-52330091) = t by omega] at v
    exact v
  · exact span a f startNE endNE t lo (by omega)

end AtlasFrontier.SwitchGuard.Gap48
