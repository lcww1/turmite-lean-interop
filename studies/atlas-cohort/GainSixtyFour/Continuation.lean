import GainSixtyFour.Preservation
import GainSixtyFour.Wraps

/-! Reuse the earlier count test by deleting a segment with no
departures at the probes. Geometry strengthens its aggregate bound. -/
namespace AtlasFrontier.GainSixtyFour
open TurmiteInterop Itinerary GainTwentyFour GainTwentyFour.Columns
open GainThirtyTwo.Projection (view)
set_option autoImplicit false
set_option maxRecDepth 4096

theorem continue_state {word : Word} {s u : State} {m : Nat} (reach : walk word s m = u)
    (n : Nat) : walk word s (m+n) = walk word u n := by
  induction n with
  | zero => exact reach
  | succ n ih => exact congrArg (TurmiteInterop.step word) ih

attribute [local irreducible] walk

theorem skip {word : Word} {s u : State} {m : Nat} (reach : walk word s m = u)
    {z : Cell} (fresh : ∀ i, i < m → pos word s i ≠ z) (n : Nat) :
    rank (pos word s) z (m+n) = rank (pos word u) z n := by
  induction n with
  | zero => exact zero_rank fresh
  | succ n ih =>
    have eq : pos word s (m+n) = pos word u n := congrArg State.cell (continue_state reach n)
    rw [Nat.add_succ,rank,rank,ih,eq]

abbrev visits (n : Nat) (z : Cell) := rank (pos w saved) z n

theorem resume (eq : walk w blank 67108864 = saved) :
    walk w GainFiftySix.saved 8388608 = saved :=
  (GainFiftySix.replay.resume 8388608).symm.trans eq

theorem skip_probes (eq : walk w blank 67108864 = saved) (quiet : Quiet)
    (n : Nat) {z : Cell} (mem : z ∈ tests) : GainFiftySix.visits (8388608+n) z = visits n z := by
  apply skip (resume eq)
  intro i hi found
  have aligned : path (58720256+i) = pos w GainFiftySix.saved i :=
    congrArg State.cell (GainFiftySix.replay.resume i)
  have blocked := (safe (quiet (58720256+i) (by omega) (by omega))).1
  rw [aligned,found] at blocked
  exact blocked mem

theorem moves_needed (eq : walk w blank 67108864 = saved) (quiet : Quiet)
    {n : Nat} (guard : Permitted saved n) (ok : (view (walk w saved n)).accepts = true) :
    visits n (-169,90) % 7 = 5 ∧ 121 ≤ (sample.map (visits n)).sum ∧
    12 ≤ (stripe.map (visits n)).sum ∧ 133 ≤ (tests.map (visits n)).sum := by
  rw [← continue_state (resume eq) n] at ok
  have valid := GainThirtyTwo.Projection.valid_at GainFiftySix.endpoint
  obtain ⟨touch,_,right,_⟩ := GainFiftySix.visits_needed valid ok
  obtain ⟨pose,digits,_⟩ := (GainFiftySix.view_visits valid _).mp ok
  rw [continue_state (resume eq) n] at pose
  rw [skip_probes eq quiet n (by decide : (-169,90) ∈ tests)] at touch
  have same : stripe.map (GainFiftySix.visits (8388608+n)) = stripe.map (visits n) := by
    apply List.map_congr_left
    intro z mem
    exact skip_probes eq quiet n (List.mem_append.mpr (Or.inr mem))
  rw [same] at right
  have left : 121 ≤ (sample.map (visits n)).sum := by
    apply sample_moves (by rfl) (congrArg Probe.Pose.cell pose) guard
    intro z mem
    change visits n z % 7 = _
    rw [← skip_probes eq quiet n (List.mem_append.mpr (Or.inl mem))]
    exact digits z mem
  refine ⟨touch,left,right,?_⟩
  rw [tests,List.map_append,List.sum_append]
  omega

end AtlasFrontier.GainSixtyFour
