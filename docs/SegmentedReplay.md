# Exact segmented replay in Lean

[Library source](../TurmiteInterop/SegmentedReplay.lean) · [Atlas bridge](../studies/atlas-cohort/Frontier/Replay.lean) · [Two complete walks](../studies/atlas-cohort/SHORT.md)

A replay divides a long walk into independently checked segments. Each checkpoint contains the head position, incoming direction and the entire tape in a fixed rectangle. The mathematical tape outside it is zero. A proposed endpoint may come from any program. Lean recomputes every step and checks every checkpoint bit.

## Try a two-step proof

The rectangle has western and southern coordinates −1 and 0, width and height two, and one bit per phase. The first departure writes bit 1. The second writes bit 0. After the second move the head is just outside the rectangle. A third departure would fail the check.

```lean
import TurmiteInterop.SegmentedReplay

open TurmiteInterop TurmiteInterop.Replay

def ant : Word := ⟨[.left,.right],by decide⟩
def box : Frame := ⟨-1,0,2,2,1⟩
def mid : Snapshot := ⟨(-1,0),.west,2⟩
def last : Snapshot := ⟨(-1,-1),.south,3⟩

theorem first : box.Segment ant initial mid 1 :=
  Frame.certify (by decide +kernel)

theorem second : box.Segment ant mid last 1 :=
  Frame.certify (by decide +kernel)

example : walk ant blank 2 = box.decode last :=
  (first.append second).from_blank.1

example : box.Segment ant initial last 2 :=
  Frame.chain_sound (parts := [(1,mid),(1,last)]) (by decide +kernel)

example : box.run ant 3 initial = none := by decide +kernel
```

## Construct a certificate

1. Choose a frame covering every **departure**. The landing after the last move need not be inside. Choose enough bits for all phases of the literal word. The checker rejects any write that would overflow a digit.
2. Record checkpoints after completed moves. For position (x,y), the row-major slot is (x − west) + width × (y − south). Its unsigned phase starts at bit `bits * slot`. The southwest cell occupies the least significant bits. A write increments the old phase modulo the word length. Repeated visits can wrap any number of times.
3. Use `Frame.certify` for each local segment length. Verify from `initial` to establish the actual blank trajectory. Assemble pieces with `Frame.Segment.append`. The intermediate state must be the same full checkpoint for both pieces. For short inputs, `Frame.chain_sound` consumes a list of length and endpoint pairs directly.
4. Use `Segment.from_blank` for the exact endpoint and the proof that all earlier writes stayed in frame. `Segment.resume` gives equality with the original mathematical walk at every subsequent time, including after it leaves the frame.

## From replay to a classified highway

[The classical example](../studies/atlas-cohort/Segmented/LR.lean) checks 9,977 moves in 39 pieces. The [shorter flexible example](../studies/atlas-cohort/Segmented/LLLLLLRRLRL.lean) checks 177 in three. Their generators propose full checkpoints. The kernel checks each segment separately and combines them in a balanced tree.

[Window.replay_entry](../studies/atlas-cohort/Frontier/Replay.lean) takes the write bound and endpoint from the same proof. It verifies the pose and all required forward-ray symbols, then derives the original entrance. `Evidence.of_replay` joins that result to the cycle certificate. [Resume](../studies/atlas-cohort/Frontier/Resume.lean) also supports a small first frame followed by a larger window, provided it contains the first frame. Its remaining hypothesis explicitly specifies the suffix walk and endpoint checks.

See [sparse replay](SparseReplay.md) for the other verifier and a proof of how to continue a 16 × 16 checkpoint on a larger frame.

## Limits

The board is one arbitrary-precision natural number. Segmentation limits individual reductions and permits reuse of checked pieces. It still evaluates every move. Saving full snapshots and updating large packed boards become expensive on large excursions. Hashes, C++ replay receipts and unchecked state transitions cannot substitute for segment proofs.
