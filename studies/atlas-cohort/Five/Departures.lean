import ShortMillion.LRLRRLRRLRRLRLL

/-! Reuse the saved states of the original blank proof. A test on
departures catches visits hidden by a return to symbol zero. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Replay

def records (t : Nat) (x : Cell) : Bool :=
  decide ((x = (-72,59) ↔ t = 670879) ∧
    (x = (-71,59) ↔ t = 670878) ∧ (x = (-112,14) ↔ t = 439984))

def History (L R : Nat) := ∀ t, L ≤ t → t < R →
  records t (orbit band.word t).cell = true

theorem History.join {L M R : Nat} (a : History L M) (b : History M R) : History L R := by
  intro t lo hi
  by_cases early : t < M
  · exact a t lo early
  exact b t (by omega) hi

def inspect (t n : Nat) (s : Snapshot) :=
  match trace band grid n s with
  | none => false
  | some xs => xs.zipIdx.all fun pair => records (t+pair.2) pair.1

theorem portion {s : Snapshot} {L R : Nat}
    (seg : grid.Segment (ant band) initial s L) (ok : inspect L (R-L) s = true) :
    History L R := by
  unfold inspect at ok
  cases e : trace band grid (R-L) s with
  | none => simp [e] at ok
  | some xs =>
    rw [e] at ok
    have h := trace_sound seg e
    intro t lo hi
    have ix : t-L < xs.length := by rw [h.1];omega
    have pass := List.all_eq_true.mp ok _ (List.getElem_mem (show t-L < xs.zipIdx.length by simpa))
    rw [List.getElem_zipIdx] at pass
    simpa only [Nat.zero_add,h.2,Nat.add_sub_of_le lo] using pass

theorem blank : grid.Segment (ant band) initial initial 0 := Frame.certify (by decide +kernel)

end AtlasFrontier.Five
