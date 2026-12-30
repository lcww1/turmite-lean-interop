# Moving-window replay in Lean

[Departure guards and partial tapes](GuardedReplay.md) · [Relative checkpoints](PatchReplay.md) · [Library source](../TurmiteInterop/MovingReplay.lean) · [Tiled replay](SparseReplay.md) · [Atlas use and timings](../studies/atlas-cohort/MOVING.md)

A walker often spends several moves inside a small region. The verifier keeps one aligned 16 × 16 tile active and updates its packed phase digits directly. When the next departure needs another tile, it saves the old tile and loads the requested one. The rest of the tape stays in a sparse tree. Each successful segment also saves the active tile before comparing the full checkpoint.

The **outer frame stays fixed**. It bounds every departure, even in a partial tile at an edge. The final arrival can be outside. The active tile moves in 16-cell increments relative to that frame. This implementation checks every move and retains all previous off-tile writes.

## A boundary crossing and return

The LR ant starts on the corner shared by four tiles. Four left turns return it to the origin. It must read the mark there and turn right on move five. Clearing that mark deletes the fourth tile, while the other three retain their values. The example splits exactly at the return and checks the full state from blank.

```lean
import TurmiteInterop.MovingReplay

open TurmiteInterop TurmiteInterop.SparseReplay

def rule : Word := ⟨[.left,.right],by decide⟩
def frame : Replay.Frame := ⟨-16,-16,32,32,1⟩
def marks : Board :=
  ((Board.empty.write 0 (1 <<< 255)).write 1 (1 <<< 240)).write 2 (1 <<< 15)
def four : Snapshot := ⟨(0,0),.north,marks.write 3 1⟩
def five : Snapshot := ⟨(1,0),.east,marks⟩

theorem first : Segment frame rule initial four 4 :=
  MovingReplay.certify (by decide +kernel)

theorem second : Segment frame rule four five 1 :=
  MovingReplay.certify (by decide +kernel)

example : walk rule blank 5 = decode frame five :=
  (first.append second).from_blank.1

example : MovingReplay.check frame rule initial 5 { five with board := four.board } = false :=
  by decide +kernel
```

## Why the same certificates work

The input and output types are `SparseReplay.Snapshot`. The checker uses the same phase width, row-major tile numbers and trie as the [sparse verifier](SparseReplay.md). To change an existing tiled segment proof, replace `SparseReplay.certify` with `MovingReplay.certify`. The result is still a `SparseReplay.Segment` and can be appended to earlier dense prefixes converted with [`of_tile`](../TurmiteInterop/ReplayTile.lean).

* `Cache.load_read` shows that reads see the current value, including zero, even when the backing tree contains an older value.
* `overwrite` and `Cache.load_write` justify postponing a write when the ant stays on one tile. The last write at that key determines the exact resulting tree.
* `advance_eq` compares one step after saving. `loop_eq` and `run_eq` lift this to every length, rule, frame and starting snapshot. Successful endpoints agree structurally, including padding and untouched branches. Both procedures also reject the same departures and phase overflows.
* `check_eq` and `certify` transfer the existing full-state and departure-bound proofs. Semantically equal snapshots with different unused bits can still fail an exact checkpoint comparison. Validation of an arbitrary starting snapshot as a reachable state is a separate obligation.

For an Atlas example, the [135 extended checkpoints](../studies/atlas-cohort/Frontier320/Extended.lean) start at move 256. [`resume_plan`](../studies/atlas-cohort/Frontier320/Schedule.lean) reduces each blank classification to the remaining walk and its endpoint tests. The [benchmark](../studies/atlas-cohort/MOVING.md) separates the cost of changing checkers from the cost of changing storage format.

## Counting tile runs

Import [`TurmiteInterop.MovingProfile`](../TurmiteInterop/MovingProfile.lean) to use `MovingReplay.loads` and `MovingReplay.blocks`. A run consists of consecutive departures in one tile. The first departure of a cold segment starts a run. An empty segment has zero runs and the arrival after the last step adds none. Returning to an earlier tile starts another run.

`loads_eq` proves that a successful cursor count equals the count on the mathematical walk from the decoded state. A rejected run returns no count. This measures logical changes of active tile. It cannot tell us how many processor loads, allocations or reductions occurred. The [Atlas application](../studies/atlas-cohort/Frontier320/Profile.lean) gives a worked example on 135 different blank paths.
