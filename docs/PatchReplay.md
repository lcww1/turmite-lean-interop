# Replay from tile changes

Atlas study paths refer to `studies/atlas-cohort` in the separate `turmite-atlas-proofs` project.

For choosing when to supply a full snapshot, see [mixed checkpoints and optimal layouts](CheckpointReplay.md).

[Patch library](../TurmiteInterop/PatchReplay.lean) · [Conversion](../TurmiteInterop/PatchDiff.lean) · [Tile support](../TurmiteInterop/TileSupport.lean) · [Moving replay](MovingReplay.md) · Worked example and measurements (`PATCH.md`)

Use a patch when a segment ends with many of the same tiles as it started with. A patch stores the new position and heading and a sorted list of pairs. Each pair gives a tile number and its **new packed value**. A zero clears a tile. Every omitted tile is inherited, even if the ant visited it during this segment.

## A complete two-step proof

With the ant at a corner of four tiles, the first left turn writes the lowest bit of tile 3. The next step writes bit 15 of tile 2. The second patch carries no copy of the first tile. The final comparison includes both.

```lean
import TurmiteInterop.PatchDiff

open TurmiteInterop TurmiteInterop.SparseReplay

def rule : Word := ⟨[.left, .right], by decide⟩
def frame : Replay.Frame := ⟨-16, -16, 32, 32, 1⟩
def changes : List PatchReplay.Patch :=
  [⟨(-1,0), .west, [(3,1)]⟩, ⟨(-1,-1), .south, [(2,32768)]⟩]
def finalState := PatchReplay.finish initial changes

theorem two : Segment frame rule initial finalState 2 :=
  PatchReplay.chain_sound (stride := 1) (xs := changes) (by decide +kernel)

example : walk rule blank 2 = decode frame finalState :=
  two.from_blank.1

example : finalState.board.occupied = 2 ∧ finalState.board.lookup 3 = 1 :=
  by decide +kernel

example : PatchReplay.diff initial finalState =
    (⟨(-1,-1), .south, [(2,32768),(3,1)]⟩ : PatchReplay.Patch) := by
  decide +kernel

example : PatchReplay.diff finalState initial =
    (⟨(0,0), .north, [(2,0),(3,0)]⟩ : PatchReplay.Patch) := by
  decide +kernel
```

## Composing proofs

* For one segment, use `PatchReplay.certify` with a proof of `PatchReplay.check f w a n p = true`. The final snapshot is `PatchReplay.apply a p`. You may start from a nonblank snapshot, provided you separately justify its relation to the trajectory of interest.
* For a list of equally spaced patches, `chain_sound` checks each checkpoint in order. Its result has length `stride * xs.length`. For different segment lengths use `SparseReplay.Segment.append` on individual proofs.
* You can interleave full endpoints verified with `MovingReplay.certify`. A named full snapshot periodically breaks the dependency on previous patch expressions. The 16,384-step proof (`Patch/LLRRRRLRRLRLRLRR.lean`) checks seven relative endpoints followed by a full endpoint in each group of eight.
* A change of frame requires a proof that the previous tape is preserved and the previous departures fit. This conversion (`Patch/Bridge.lean`) is for one specific pair of aligned frames, at any phase width.

## Converting existing checkpoints

Use `PatchReplay.diff a b` with two snapshots from the same tile layout. The procedure compares nonzero tile keys on both sides so that a disappearance becomes an explicit zero. `valid_diff` proves format validity. `lookup_diff` recovers the target value at every key. The second conversion in the example illustrates a deletion, independently of whether a walk connects the two snapshots.

On pruned boards, `apply_diff` reconstructs the entire target trie. `check_diff` proves that replacing an existing full endpoint by its patch preserves both acceptance and rejection. `check_diff_of_run` needs only pruning of the source and a successful moving replay. `diff_apply` recovers a valid patch between its own endpoints.

For a compact certificate, run the constructor during generation and retain the resulting patch literal. Writing `diff a b` in the proof with a full literal for `b` keeps that literal in the source. Conversion enumerates both supports and uses insertion sort on changed keys. Sorting can take quadratically many comparisons in the number of changed keys. The replay checker consumes the supplied sorted entries directly.

## Guarantees and limits

`check_iff` reduces success to format validity and exact equality with the moving verifier's result. Every departure is replayed. Equality covers the full trie, pose and heading. Two distinct raw snapshots can decode to the same mathematical state because of unused bits. Their interchange is never assumed. Starting from a noncanonical trie may cause a rejection if structural normalization cannot be expressed by changed tile values alone.

`valid_iff` excludes duplicate keys, unsorted writes and writes of the existing value. `mem_iff` identifies exactly the changed keys and their resulting values. `unique` gives **at most one** valid patch for fixed raw endpoints. A format check alone does not verify a walk. `ink_unlisted` proves cell preservation for accepted patches. These are statements about endpoints. An ant may change a cell and restore it before the next checkpoint.

`Board.mem_support`, `Board.nodup_support` and `Board.length_support` identify `Board.occupied` with the number of nonzero tile keys, even for an unpruned trie. Nonzero lattice cells and memory consumption are separate quantities.
