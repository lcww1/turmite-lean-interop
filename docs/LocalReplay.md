# Reuse a finite part of a walk

A segment can recur even as the board grows. To reuse a proof, decide what agrees at the two starts.

| Available evidence | Import | Conclusion |
| --- | --- | --- |
| Same rule and initial phases at all translated departure cells | [LocalReplay](../TurmiteInterop/LocalReplay.lean) | Translated positions, headings and equal reads, plus the full target endpoint |
| Same rule and enough matching turns at each cell | [TurnReplay](../TurmiteInterop/TurnReplay.lean) | Translated positions and headings, plus the full target endpoint. Reads can differ |
| Blank opening of another rule of the same length, with no phase wraps | [SeedTransfer](../TurmiteInterop/SeedTransfer.lean) | Identical states at every time up to the endpoint if the used letters agree |

All three verifiers work with finite Lean data. A search program can propose a match. The proof obligations remain in Lean.

## A translated two-move example

The head starts facing north and goes west and then south. Both departures read zero. The first walk finishes outside its frame. On the second walk the two writes straddle a tile boundary. The painted landing and an unrelated painted cell must survive.

```lean
import TurmiteInterop.LocalReplay

namespace Example
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.LocalReplay

def lr : Word := ⟨[.left,.right],by decide⟩
def src : Replay.Frame := ⟨-1,0,2,1,1⟩
def done : Snapshot := ⟨(-1,-1),.south,.node 3 .empty .empty⟩
def area : List Cell := [(0,0),(-1,0)]

/-- The source lands outside its frame. Neither the source nor the target
must read the phase there during these two moves. -/
theorem checked : sourceCheck src lr initial 2 done area = true := by decide +kernel

theorem original : Segment src lr initial done 2 := sourceSegment checked

theorem block : Certificate lr (SparseReplay.decode src initial)
    (SparseReplay.decode src done) 2 area := source checked

/-- The target has a painted landing and a second unrelated painted cell.
The two writes are on opposite sides of a tile boundary. -/
def frame : Replay.Frame := ⟨0,-1,17,2,1⟩
def start : Snapshot := ⟨(16,0),.north,.node 32769 .empty .empty⟩
def finish : Snapshot := ⟨(15,-1),.south,.node 2147516417 (.node 65536 .empty .empty) .empty⟩

theorem translated : Segment frame lr start finish 2 :=
  LocalReplay.certify (v := (16,0)) block (by decide +kernel)

theorem inherited :
    ink lr (SparseReplay.decode frame start) 2 (15,-1) = 1 ∧
    ink lr (SparseReplay.decode frame start) 2 (0,-1) = 1 := by
  unfold ink
  rw [translated.destination]
  decide +kernel

end Example
```

1. Give `sourceCheck` a [sparse frame and two snapshots](SparseReplay.md) together with a list covering every departure. Include each site once to keep the check small. A site used only as the final landing can be omitted.
2. Use `source` to get the reusable certificate. `sourceSegment` also supplies the ordinary source proof. The mathematical theorem `LocalReplay.of_walk` can start from an existing proof with a coverage argument.
3. Supply the target translation and both target snapshots. `certify` checks the pose, phase agreement, bounds, representability and complete destination. Writes use the target frame. The function `splice` retains the target tape off the translated footprint.
4. Join the resulting segment with `SparseReplay.Segment.append`. To identify an actual earlier occurrence, prove both starts from the same initial state. The [occurrence log](../studies/atlas-cohort/LocalStudy/Occurrences.lean) uses `Segment.resume` and `Certificate.observation` for this extra step.

## Different phases can generate the same turns

With `TurmiteInterop.TurnReplay`, list pairs of a departure cell and its number of departures. The source check verifies the counts. On a site visited j times, `agrees` compares the next j cyclic letters from the two initial phases. Each translated target phase advances by its **own** visit count modulo the rule length. Copying the source's final phase would be unsound.

Use `TurnReplay.source`, then `TurnReplay.certify` with the desired translation. `Certificate.prefix` gives the intermediate poses. In the [64-move example](../studies/atlas-cohort/LocalStudy/TurnExample.lean), two target phases differ from the source and one wraps. These finite coincidences alone imply no infinite periodicity.

## Borrow a blank opening

Start with a [dense](SegmentedReplay.md) proof `f.Segment w Replay.initial b n`. Supply a list of distinct sites and a bound k. `SeedTransfer.check` requires equal word lengths, equal letters at indices below k, a sum of n over the listed final phases and a bound of k on each. Each step raises this sum by at most one. Equality forces every increment to be accounted for and rules out a wrap. Consequently every phase read was strictly below k.

`SeedTransfer.sound` gives equality at every time through n. `SeedTransfer.certify` returns the new segment at the same cost in moves. A failed check is inconclusive. In particular, wraps can defeat the sum test even for identical walks. See the [opening constructors](../studies/atlas-cohort/Frontier726/Opening.lean) and [failure tests](../Tests/SeedTransfer.lean). For sparse boards, use the underlying theorem `SeedTransfer.walk_eq` with the decoded endpoint. A [worked transfer](../studies/atlas-cohort/LocalStudy/Transfer.lean) proves equality for 1,327 steps and separation at the next move.

## When to try reuse

Short matches require extra checkpoints. For the [measured Atlas sample](../studies/atlas-cohort/LOCAL.md), regular direct replay was faster overall in one timing run per module on a busy machine. Compare with the same boundaries and with a regular schedule before choosing an encoding. The [study verifier](../studies/atlas-cohort/verify_726.py) compiles the example above.
