# Sparse tiled replay in Lean

Atlas study paths refer to `studies/atlas-cohort` in the separate `turmite-atlas-proofs` project.

[Moving-window follow-up](MovingReplay.md) · [Library](../TurmiteInterop/SparseReplay.lean) · [Dense prefix conversion](../TurmiteInterop/ReplayTile.lean) · Comparison on two blank walks (`SPARSE.md`) · [Dense replay](SegmentedReplay.md)

A sparse checkpoint stores the head position, incoming heading and a tree of packed 16 × 16 tiles. Absent tiles read as zero. A fixed rectangle still bounds every departure. Use the dense verifier for small boards unless the tiled format solves a specific storage problem. On the two walks measured so far, the tiled format reduces source size on wide frames at a cost in compiled bytes and checking time.

## Start dense and continue on a wider board

Here the first move leaves a 16 × 16 tile. The second move needs room to its west. The proof reuses the first move by placing its saved board in the right tile of a 32 × 16 frame. After two moves the newly written bit is at slot 15 of the left tile.

```lean
import TurmiteInterop.ReplayTile

open TurmiteInterop TurmiteInterop.SparseReplay

def ant : Word := ⟨[.left,.right],by decide⟩
def small : Replay.Frame := ⟨0,0,16,16,1⟩
def mid : Replay.Snapshot := ⟨(-1,0),.west,1⟩
def large := widen small 1 0 0 0
def last : Snapshot := ⟨(-1,-1),.south,.node 32768 (.node 1 .empty .empty) .empty⟩

theorem first : small.Segment ant Replay.initial mid 1 :=
  Replay.Frame.certify (by decide +kernel)

theorem second : Segment large ant (liftTile 1 0 0 mid) last 1 :=
  certify (by decide +kernel)

example : walk ant blank 2 = decode large last :=
  ((of_tile 1 0 0 0 rfl rfl first).append second).from_blank.1

example : run large ant 1 last = none := by decide +kernel
```

`widen` takes the numbers of extra tiles to the west, east, south and north, in that order. `liftTile` takes the first three counts. The north margin does not affect the index. `decode_liftTile` proves equality of the entire infinite states, including all cells outside the small tile. `of_tile` also carries the earlier write bound into the larger frame. It requires a 16 × 16 dense prefix from blank with the same phase width. The Atlas application (`Frontier256/Checked.lean`) makes this conversion available for 297 prefixes.

The new frame must line up with the original tile. For example, the Atlas prefixes use −8,8)². Adding four tiles on each side gives [−72,72)². The benchmark square [−64,64)² has a different tile origin and cannot use this direct conversion. In the Atlas theorem `tiled_prefix`, the arguments `l e s n` specify left, east, south and north margins in tiles. The prefix length stays fixed at 256 moves.

## Interface and trust boundary

* `check` compares every bit of a proposed endpoint, together with the pose. `certify` turns success into `Segment`. Use `Segment.append` to join independently checked pieces or `chain_sound` for short lists. Use `Segment.resume` to continue the mathematical walk without a bound on later motion.
* `run` fails if a departure lies outside the frame or a new phase would overflow its digit. The last arrival can lie outside. Checkpoints for a chain from `initial` must match the actual computed tree exactly. Starting at an arbitrary checkpoint establishes facts about that decoded state only.
* `tile` numbers tiles by rows from the southwest, with a ceiling division for tiles per row. `slot` numbers digits within a tile from 0 through 255. Bit offset is the slot times the number of bits per phase. The tree stores tile zero at its root. Keys 2k+1 and 2k+2 descend left and right respectively and continue with key k.
* `Board.write_pruned` and `run_pruned` preserve the absence of redundant zero subtrees. `Board.ext_lookup` gives structural uniqueness of pruned trees with identical **tile values**, including unused bits. Equality of the decoded states alone need not determine padding or tiles outside the frame. `Board.write_restore` shows that restoring a previous tile value in a pruned board recovers the original tree.
* The [optional Atlas bridge (`Sparse/Bridge.lean`) uses the same execution to establish the departure bound and endpoint reads. `Evidence.of_sparse` then combines the entrance with the panel proof.

Import `TurmiteInterop.SparseReplay` for tiled verification alone, `TurmiteInterop.ReplayTile` for conversion, or `TurmiteInterop` for both. These imports have no dependency on the Atlas study.
