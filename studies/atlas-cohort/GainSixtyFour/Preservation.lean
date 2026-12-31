import GainSixtyFour.Threshold
import GainSixtyFour.Layout

/-! Join two guarded intervals at a frame change. All test cells keep
their previous phases and the visit counts for the remaining path
are unchanged by moving the start forward. -/
namespace AtlasFrontier.GainSixtyFour
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR GainTwentyFour GainTwentyFour.Columns
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] walk

theorem from_segment {f : Replay.Frame} {a b : Snapshot} {m n : Nat}
    (prior : Segment f w initial a m) (suffix : Guarded dry f w a b n)
    (i : Nat) (early : m ≤ i) (late : i < m+n) : dry (path i) = true := by
  have aligned : path (m+(i-m)) = pos w (decode f a) (i-m) :=
    congrArg State.cell (prior.resume _)
  rw [show m+(i-m)=i by omega] at aligned
  exact (congrArg dry aligned).trans (suffix.inside _ (by omega))

theorem safe {z : Cell} (ok : dry z = true) : z ∉ tests ∧ allow z = true := by
  have off : tests.all (fun a => !dry a) = true := by decide +kernel
  constructor
  · intro mem
    have no := List.all_eq_true.mp off _ mem
    rw [ok] at no
    contradiction
  simp only [dry,allow,decide_eq_true_eq] at ok ⊢
  omega

def Quiet := ∀ i, 58720256 ≤ i → i < 67108864 → dry (path i) = true

theorem all_guarded (quiet : Quiet) (seg : Segment grid w initial at67108864 67108864) :
    Guarded allow grid w initial at67108864 67108864 := by
  refine ⟨seg,?_⟩
  rw [SparseReplay.start]
  intro i lt
  by_cases old : i < 58720256
  · exact GainFiftySix.guarded.from_blank.2 _ old
  exact (safe (quiet i (by omega) lt)).2

theorem once_of_quiet (quiet : Quiet) {i : Nat} (lt : i < 67108864) :
    ((path i).1 ≤ -169 ∧ 90 ≤ (path i).2 ↔ i = 58337301) := by
  by_cases old : i < 58720256
  · exact GainFiftySix.once i old
  have ok := quiet i (by omega) lt
  simp only [dry,decide_eq_true_eq] at ok
  omega

theorem stable (quiet : Quiet) {k : Nat} (le : k ≤ 8388608) {z : Cell} (mem : z ∈ tests) :
    (walk w blank (58720256+k)).symbols z = GainFiftySix.offset z := by
  rw [GainFiftySix.replay.resume]
  have avoid (i : Nat) (hi : i < k) : dry (pos w GainFiftySix.saved i) = true := by
    have aligned : path (58720256+i) = pos w GainFiftySix.saved i :=
      congrArg State.cell (GainFiftySix.replay.resume i)
    rw [← aligned]
    exact quiet _ (by omega) (by omega)
  have off : dry z = false := Bool.eq_false_iff.mpr fun h => (safe h).1 mem
  exact (GuardedReplay.untouched avoid off).trans (GainFiftySix.probe_start mem)

end AtlasFrontier.GainSixtyFour
