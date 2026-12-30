import GainSixteen.ExactMask
import Balance.Encode

/-! A precise specification for the terminal test. It does not require a
particular candidate tape, or constrain the earlier support. -/
namespace AtlasFrontier.GainSixteen
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways
open LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] orbit

variable {t : Nat} {s : Snapshot}

theorem admission_iff (reached : walk (ant band) blank t = decode destination s) :
    GainOnly.accepts start tests s = true ↔ Arrival t :=
  ExactMask.iff_entry (r := GainOnly.screen) (bits := 3) (by decide)
    GainOnly.layout.1 layout ExactMask.computed reached

theorem extra_iff (reached : walk (ant band) blank t = decode destination s) :
    passes s = true ↔ extraCheck t := by
  unfold extraCheck
  change _ ↔ rightPhase ((PowerTransfer.state (orbit band.word t)).symbols extra)
  rw [← Ray.state_orbit]
  unfold Ray.state
  rw [reached,passes,decide_eq_true_eq]
  rfl

/-- Once the whole terminal state is represented, the pose, six masks
and one digit are equivalent to the entrance together with the claim. -/
theorem exact_test {i : Nat}
    (reached : walk (ant band) blank (i+2+50) = decode destination s) :
    acceptsAll s = true ↔ Arrival (i+2+50) ∧ Short62.Proved (claimAt i) := by
  rw [acceptsAll,Bool.and_eq_true,admission_iff reached,extra_iff reached]
  exact ⟨fun h => ⟨h.1,(proved_iff h.1).mpr h.2⟩,fun h => ⟨h.1,(proved_iff h.1).mp h.2⟩⟩

def Supported (t : Nat) := ∀ z, (Ray.state t).symbols z ≠ 0 → destination.Inside z

/-- The three-bit width suffices for any state reached from blank.
Only the support at the final time needs to fit. -/
theorem terminal_iff {i : Nat} :
    (∃ s, Ray.state (i+2+50) = decode destination s ∧ acceptsAll s = true) ↔
    Supported (i+2+50) ∧ Arrival (i+2+50) ∧ Short62.Proved (claimAt i) := by
  constructor
  · rintro ⟨s,eq,ok⟩
    refine ⟨?_,(exact_test eq).mp ok⟩
    unfold Supported
    rw [eq]
    exact (Balance.fits_decode destination s).1
  · rintro ⟨support,h⟩
    have fits : Balance.Fits destination (Ray.state (i+2+50)) := by
      refine ⟨support,fun z => ?_⟩
      exact Nat.lt_trans (valid_walk (valid_blank _) _ z) (by decide)
    have eq := (Balance.decode_encode destination _ fits).symm
    exact ⟨_,eq,(exact_test eq).mpr h⟩

end AtlasFrontier.GainSixteen
