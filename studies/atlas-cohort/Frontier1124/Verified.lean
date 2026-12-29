import Frontier1124.Coverage
import Frontier1124.Residue
import Frontier1124.Samples

/-! Tie both horizons of the new frequent word to the actual blank walk.
The alternative replay does not enlarge the census or the schedule. -/
namespace AtlasFrontier.Short.Through1124
open TurmiteInterop TurmiteInterop.SparseReplay
open RunLLLLLRLLLLRRRLRR TurmiteLean.Highways.Frontier.LLLLLRLLLLRRRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem alternative_matches_schedule :
    ∃ p ∈ schedule, p.row = track.row ∧ p.steps = 16384 ∧ p.frame = wide ∧ p.last = at16384 ∧
      Segment p.frame (ant p.row.band) initial p.last p.steps := by
  have idx : 716 < schedule.length := by rw [horizons.1]; decide
  exact ⟨schedule[716],List.getElem_mem idx,rfl,rfl,rfl,rfl,Long.replay⟩

theorem same_walk :
    SparseReplay.decode Sample5.grid Sample5.at8192 = walk (ant band) blank 8192 ∧
    SparseReplay.decode wide at16384 = walk (ant band) blank 16384 :=
  ⟨Sample5.replay.from_blank.1.symm,Long.replay.from_blank.1.symm⟩

theorem separated (s : Sample) (e : Frequency.Edge s.rule s.program)
    (mem : e ∈ s.edges) (different : e.different = 16) (k : Nat) (hk : k < 16) :
    old s.rule blank (e.earlier+k) ≠ old s.rule blank (e.later+k) ∧
    letter s.rule (old s.rule blank (e.earlier+k)) = .left ∧
    letter s.rule (old s.rule blank (e.later+k)) = .left := by
  have split (t : Nat) : walk s.rule blank (t+k) = walk s.rule (walk s.rule blank t) k := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (step s.rule) ih
  have h := s.left e mem k hk
  refine ⟨?_,(e.letters k hk).symm.trans h,h⟩
  unfold old
  rw [split,split e.later]
  exact Through876.all_different (e.count.trans different) hk

end AtlasFrontier.Short.Through1124
