module

public import Frontier.Atlas.Propagation
public import PowerTransfer.Adapter
public import TurmiteInterop.LeastTranslation
public import TurmiteInterop.VisitCount

@[expose] public section


/-! Recover a chronological block on the actual walk from a packed entrance.
The prepared state and the actual state need only agree on forward rays. -/
namespace AtlasFrontier
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
variable {b : Zone} {a z : Packed} {n T : Nat} {s : TurmiteLean.Highways.State}

def departures (b : Zone) : Nat → Packed → List Cell
  | 0, _ => []
  | n+1, a => a.cell :: departures b n (b.bump a)

/-- The safe packed replay supplies all departures, including repeated cells. -/
theorem departures_eq (hit : b.Entry a s) (ok : b.replay n a = some z) :
    departures b n a = (List.range n).map fun i => (runFrom b.word s i).cell := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    rw [Zone.replay] at ok
    split at ok
    next safe =>
      have next : b.Entry (b.bump a) (runFrom b.word s 1) := by
        unfold Zone.Entry
        rw [b.bump_ok safe]
        exact step_matches b.word hit (b.use safe.1)
      have cell : s.cell = a.cell := by simpa [Zone.expand] using hit.cell
      rw [departures,ih next ok,List.range_succ_eq_map,List.map_cons,List.map_map]
      simp only [Function.comp_def,run_add,Nat.one_add]
      rw [show runFrom b.word s 0 = s from rfl,cell]
    next => contradiction

theorem physical (w : TurmiteLean.Highways.Word) (s : TurmiteLean.Highways.State) (t : Nat) :
    pos (PowerTransfer.word w) (PowerTransfer.state s) t = (runFrom w s t).cell := by
  have eq : TurmiteLean.Highways.Memory.walk w s t = runFrom w s t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (TurmiteLean.Highways.step w) ih
  rw [PowerTransfer.position]
  exact congrArg TurmiteLean.Highways.State.cell eq

theorem actual_block (hit : b.Entry a (runFrom b.word s T)) (ok : b.replay n a = some z) :
    departures b n a =
      (List.range n).map fun i => pos (PowerTransfer.word b.word) (PowerTransfer.state s) (T+i) := by
  rw [departures_eq hit ok]
  simp only [run_add,physical]

/-- The Atlas tail is indexed by copy and phase. The library asks for a
one-period translation at every physical step from T. -/
theorem translation (tail : b.Tail n (runFrom b.word s T)) :
    Translates (PowerTransfer.word b.word) (PowerTransfer.state s) T n b.drift := by
  have copies (k j : Nat) (hj : j < n) :
      (runFrom b.word s (T+(n*k+j))).cell =
      TurmiteLean.Highways.Frontier.shift b.drift k (runFrom b.word s (T+j)).cell := by
    rw [← run_add _ s T _,← run_add _ s T j]
    exact congrArg TurmiteLean.Highways.Reading.cell (tail.2.2 k j hj)
  intro t ht
  let j := (t-T)%n
  let k := (t-T)/n
  have hj : j < n := Nat.mod_lt _ tail.1
  have decomp : t = T+(n*k+j) := by
    have := Nat.mod_add_div (t-T) n
    unfold j k
    omega
  rw [physical,physical,decomp,show T+(n*k+j)+n = T+(n*(k+1)+j) by rw [Nat.mul_succ]; omega,
    copies (k+1) j hj,copies k j hj,← next_shift]
  simp [TurmiteLean.Highways.Frontier.shift,TurmiteInterop.shift]

end AtlasFrontier
