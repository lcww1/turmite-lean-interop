# Guard a replay and reuse it on a different tape

[Verifier](../TurmiteInterop/GuardedReplay.lean) · [Transfer](../TurmiteInterop/GuardedTransfer.lean) · [Tests](../Tests/Guarded.lean) · [When a zero region proves avoidance](Corner.md) · [Worked Atlas application](../studies/atlas-cohort/SWITCH-GUARD.md)

Use `import TurmiteInterop.GuardedTransfer` in a project pinned to a revision that contains these modules. The original v0.1.0 tag predates them. The public entry point `import TurmiteInterop` also brings them into scope.

## Which cells must match?

A proof of `Guarded allow frame word a b n` contains a [sparse segment](SparseReplay.md) and a guarantee about **every departure** at times 0 through *n* − 1. Each such cell must be inside the storage frame and pass the Boolean test `allow`. The endpoint can lie outside either region. The test can exclude an infinite quadrant or limit replay to the tiles selected for a later proof.

Here the ant lands on a forbidden cell on its first move. One move succeeds. A second departure there would be rejected. The rule has a single phase, so checking the final digits alone cannot tell us that it has entered the forbidden half-plane.

```lean
import TurmiteInterop.GuardedTransfer

open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay

def turnLeft : Word := ⟨[.left],by decide⟩
def frame : Replay.Frame := ⟨-1,-1,2,2,1⟩
def allow (z : Cell) := decide (z.1 ≥ 0)
def west : Snapshot := ⟨(-1,0),.west,.empty⟩

theorem one : Guarded allow frame turnLeft initial west 1 :=
  GuardedReplay.certify (by decide +kernel)

example : MovingReplay.check frame turnLeft initial 4 initial = true := by decide +kernel
example : GuardedReplay.check allow frame turnLeft initial 4 initial = false := by decide +kernel

example (t : State) (h : Agree (region allow frame) blank t) :
    (walk turnLeft t 1).cell = (-1,0) := by
  have atStart : Agree (region allow frame) (decode frame initial) t := by
    rwa [SparseReplay.start]
  exact (one.transfer atStart).1.cell.symm
```

## Using a small input for a large state

1. Choose a source with the desired pose and the known digits. Mark the allowed cells. One choice is a bitset indexed by `SparseReplay.tile`.
2. Prove the replay with `GuardedReplay.certify`. For an existing ordinary segment, `of_frame` suffices if the frame implies the guard. Compose adjacent segments with `Guarded.append`. Relax the test with `Guarded.weaken` when the two pieces have different restrictions.
3. Prove `Agree (region allow frame) (decode frame a) t`. This compares the cell, heading and digits on the intersection of the frame and the allowed cells. To compare whole tiles, `agree_tiles` needs a coverage proof for all allowed cells. A superset of the required tiles works.
4. Apply `checked.transfer`. It proves the final pose and agreement on the same region, and shows that every target departure stays there. The proof proceeds by induction because equal reads give equal turns and update the same site. Use `GuardedReplay.untouched` to retain information about the target outside that region.

Deleting a nonzero tile can change the full board. Transfer makes no claim that the target equals the reduced source everywhere. The [switch application](../studies/atlas-cohort/SwitchGuard/Handoff.lean) transfers a replay using 1,090 tiles and extracts a later 154-cell sample. Its incoming pose, allowed digits and earlier avoidance obligation remain explicit.
