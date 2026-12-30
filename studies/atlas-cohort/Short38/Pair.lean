import Short38.Inside
import Short38.Batch6

/-! Witness the two different ways a deficit of two arises. In the
period-46 case it matters that the paired step is strictly before the wrap. -/
namespace AtlasFrontier.Short38
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 LastFailure Rectangle LastFailure.Edges TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] orbit

def Paired (r : Record) (i : Nat) :=
  ∀ f, Windows r f → joint r.c.word r.c.lag (r.c.obs+i) (f i) (f (i+1)) = 1

theorem locate {r : Record} {a : Snapshot} {g : Frame} {xs : List Cell} {i : Nat}
    (start : g.Segment (ant r.c.band) initial a r.c.obs)
    (path : trace r.c.band g r.c.lag a = some xs)
    (u v : Profile)
    (x : u.check u.box r.c.lag (xs ++ xs.map (shift r.c.drift 1)) = true)
    (y : v.check v.box r.c.lag (xs ++ xs.map (shift r.c.drift 1)) = true)
    (atU : u.lo ≤ i ∧ i < u.stop) (atV : v.lo ≤ i+1 ∧ i+1 < v.stop)
    (idx : i < xs.length)
    (ok : ¬ v.box.Inside xs[i] ∧ ¬ u.box.Inside (shift r.c.drift 1 xs[i])) :
    Paired r i := by
  have walk : Path r.c.word r.c.obs r.c.lag xs := trace_sound start path
  obtain ⟨_,_,hu⟩ := Profile.sound (walk.twice r.proof.events) x
  obtain ⟨_,le,hv⟩ := Profile.sound (walk.twice r.proof.events) y
  intro f h
  have e : (orbit r.c.word (r.c.obs+i+r.c.lag)).cell =
      shift r.c.drift 1 (orbit r.c.word (r.c.obs+i)).cell :=
    congrArg Reading.cell (r.proof.events (r.c.obs+i) (by omega))
  rw [same r.proof.positive (h i (by omega)) (hu i atU.1 atU.2).1,
      same r.proof.positive (h (i+1) (by omega)) (hv (i+1) atV.1 atV.2).1,
      joint,e,← walk.2 i idx,ite_eq_left ok]

open LLLRRRLLLLRRLLRL in
theorem at4 : Paired result 4 :=
  locate (xs := path) seg7702 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLLRRRLLLLRRLLRL in
theorem at362 : Paired result 362 :=
  locate (xs := path) seg7702 (by decide +kernel) plan[12] plan[13]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLRRLRLRRLL in
theorem at32 : Paired result 32 :=
  locate (xs := path) seg12247 (by decide +kernel) plan[1] plan[2]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

end AtlasFrontier.Short38
