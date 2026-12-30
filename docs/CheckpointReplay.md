# Mixing full checkpoints and patches

Atlas study paths refer to `studies/atlas-cohort` in the separate `turmite-atlas-proofs` project.

[Replay](../TurmiteInterop/CheckpointReplay.lean) · [Cost model](../TurmiteInterop/CheckpointCost.lean) · [Accounting](../TurmiteInterop/CheckpointAccounting.lean) · Study (`FRONTIER576.md`) · Timings (`REUSE.md`)

Use a full checkpoint to end a run of dependent patches. Each full checkpoint must match the complete board, cell and heading obtained by replaying from the previous state. This example drops an inherited tile in the last test. Lean rejects the damaged board even though the ant never returned to that tile.

```lean
import TurmiteInterop.CheckpointPlanner
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.CheckpointReplay

def rule : Word := ⟨[.left, .right], by decide⟩
def frame : Replay.Frame := ⟨-16, -16, 32, 32, 1⟩
def first : Checkpoint := .patch ⟨(-1,0), .west, [(3,1)]⟩
def lastState : Snapshot := ⟨(-1,-1), .south, (Board.empty.write 3 1).write 2 32768⟩
def steps := [first, Checkpoint.full lastState]

theorem two : Segment frame rule initial (finish initial steps) 2 :=
  chain_sound (stride := 1) (cs := steps) (by decide +kernel)

example : walk rule blank 2 = decode frame lastState := two.from_blank.1

example : (plan [(1,1),(1,3),(2,2)]).bits = [true,false,true] :=
  by decide +kernel

example : chain frame rule initial 1
    [first, .full ⟨(-1,-1), .south, Board.empty.write 2 32768⟩] = false :=
  by decide +kernel
```

## Reuse an existing proof

* Keep the same frame and word. Import a theorem of type `Segment f w a b m` and give it to `CheckpointReplay.resume` along with the check of the new list starting at **exactly** `b`. The conclusion covers `m + stride * cs.length`. For unequal strides compose with `Segment.append`. A frame change needs a separate transport proof.
* For a full snapshot at every boundary, a named Lean definition can supply an unchanged packed value to many boards. This continuation (`Reuse/LLRRRRLRRLRLRLRR.lean`) imports a checked prefix and then uses independent full boards with shared values. Corruption of any reference still fails the full comparison. Local checking of a continuation assumes its imported proof. Use fresh kernel replay to check both.
* Given candidate full states tagged with Boolean choices, `encode` takes `true` to mean full and `false` to mean the canonical [patch](PatchReplay.md). With pruned input boards, `encode_eq` preserves acceptance, rejection and the final represented snapshot. A pruned trie contains no empty leaf nodes.

## Choosing checkpoints

`bounded n n` permits at most n patches in succession, including a trailing run. The stricter policy `Legal` requires every patch to be immediately followed by a full state. A nonempty legal list ends full. The proof of replay itself accepts either policy or arbitrary placements.

`prices` records two counts at each boundary. A relative checkpoint costs one value per changed tile, including zero for deletion. A full checkpoint costs one value per occupied tile. The initial board is common to all choices. `optimal` checks every legal choice for the given number of boundaries, minimizing the sum and breaking ties by fewer patches. Several layouts can tie. Exhaustive enumeration suits short lists.

For an accepted chain starting on a pruned board, `supplied_eq` relates the actual payload count to these prices. `realize` gives a successful encoding for any equal-length layout. `same_prices` shows any two successful chains of equal length have the same prices and final state for fixed initial state, frame, word and stride. `best_chain` compares actual counts against every successful legal competitor. See the application to 77 walks (`Frontier576/Payload.lean`).

For longer walks, [`plan`](../TurmiteInterop/CheckpointPlanner.lean) works from right to left. At each boundary it saves the best unrestricted suffix and the best suffix starting with a full snapshot. Choosing a patch uses the second suffix. Choosing a full snapshot uses the first. A final patch is excluded. `plan_best` proves legality, length, both scores and optimality at every input length. The algorithm takes one pair of decisions per slot and shares the suffix lists. Counting bit operations on large integers and the cost of computing the tile differences are separate questions.

This metric counts occurrences. It ignores keys, poses, sizes of integers, repeated references to the same literal, compiled bytes and time. Measure these separately before selecting a production format.
