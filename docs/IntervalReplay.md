# Reusing computations inside a checkpoint interval

Import [`TurmiteInterop.IntervalReplay`](../TurmiteInterop/IntervalReplay.lean) to combine direct steps and translated computations. The checker takes one start, a list of instructions, a duration and one complete destination. Operations inside the interval pass their computed state to the next operation. A local proof describes just the departure sites of its source.

Use [MovingReplay](MovingReplay.md) for ordinary intervals. Use [LocalReplay or TurnReplay](LocalReplay.md) to prepare local proofs. The following example checks the same 256-move endpoint by both routes. No Atlas files are required.

## A self-contained comparison

The word is LLLR. The two sources need four and five sites. The first source accounts for two hits whose phases may differ. The second accounts for four with the same phases. The 48 translated moves are part of the 256.

```lean
import TurmiteInterop.IntervalReplay

namespace Example
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def rule : Word := ⟨[.left,.left,.left,.right],by decide⟩
def grid : Replay.Frame := ⟨-7,-10,11,12,2⟩

/-- At move 1 the source has one painted site. Its translated targets
at moves 15 and 29 have different phases but the same eight turns. -/
def tileA : Replay.Frame := ⟨-1,-1,2,2,2⟩
def startA : Snapshot := ⟨(-1,0),.west,.node 0x400000000 .empty .empty⟩
def endA : Snapshot := ⟨(-1,0),.west,.node 0xe0000000a .empty .empty⟩
def visits : List TurnReplay.Entry := [((-1,0),2),((-1,-1),2),((0,-1),2),((0,0),2)]

theorem turn : TurnReplay.Certificate rule
    (SparseReplay.decode tileA startA) (SparseReplay.decode tileA endA) 8 visits :=
  TurnReplay.source (by decide +kernel)

/-- Five sites suffice for the source at 55 and four translated hits. -/
def tileB : Replay.Frame := ⟨1,-3,2,3,2⟩
def startB : Snapshot := ⟨(2,-1),.west,.node 0x80000000c00000000 .empty .empty⟩
def endB : Snapshot := ⟨(2,-3),.east,.node 0xc0000000600000006 .empty .empty⟩
def area : List Cell := [(2,-1),(2,-2),(1,-2),(1,-3),(2,-3)]

theorem block : LocalReplay.Certificate rule
    (SparseReplay.decode tileB startB) (SparseReplay.decode tileB endB) 8 area :=
  LocalReplay.source (by decide +kernel)

def parts : List (Part rule) :=
  [.direct 1,.turnSeed turn,.direct 6,.turnHit (1,1) turn,.direct 6,.turnHit (2,0) turn,
   .direct 18,.seed block,.direct 18,.exactHit (-1,-1) block,.direct 44,
   .exactHit (-3,-3) block,.direct 44,.exactHit (-5,-5) block,.direct 44,
   .exactHit (-7,-7) block,.direct 11]

def finish : Snapshot := ⟨(-6,-8),.north,
  .node 0x3c000000c30000030b00000306000000c1800000306000000c1800000306000000c180000033d000000f50000003c .empty .empty⟩

theorem mixed : Segment grid rule initial finish 256 :=
  IntervalReplay.certify (parts := parts) (by decide +kernel)

theorem direct : Segment grid rule initial finish 256 :=
  MovingReplay.certify (by decide +kernel)

theorem counts :
    duration parts = 256 ∧ seeded parts = 2 ∧ hits parts = 6 ∧ reused parts = 48 :=
  by decide +kernel

end Example
```

## Choosing the instructions

| Instruction | What the checker does |
| --- | --- |
| `.direct n` | Advances the moving tile interpreter for n physical moves |
| `.seed p` or `.turnSeed p` | Checks the compact source at its original coordinates with exact phase agreement. Counts one source and zero translated moves |
| `.exactHit v p` | Requires the same phases on translated departure cells, then copies their final phases |
| `.turnHit v p` | Requires enough matching turns at each cell. Advances each target phase by the certified number of visits, modulo the word length |

A hit must have a nonzero displacement and positive duration. Both forms preserve the target background outside the translated footprint. The source frame can be much smaller than the target frame. The source can finish outside its own rectangle since the checker only needs the departure sites.

The checker requires the sum of all durations to equal the proposed interval length. `IntervalReplay.certify` returns an ordinary `SparseReplay.Segment`. Compose these segments with `Segment.append` or continue from a proved endpoint using `Segment.resume`. The [tests](../Tests/IntervalReplay.lean) include incorrect translations, a changed seed, a wrong duration and mismatched destinations.

## When the earlier occurrence matters

The library accepts a valid source from any compatible starting state. The proof of a target interval does not depend on proving the source was encountered earlier on that walk. To make the latter claim, [the Atlas study](../studies/atlas-cohort/INTERVALS.md) also checks the following.

* [Observe](../studies/atlas-cohort/Frontier876/Observe.lean) connects each operation to the mathematical walk. `observed_turn` relates every pose including the landing. `observed_instruction` relates departures.
* [Reads](../studies/atlas-cohort/Frontier876/Reads.lean) counts the departures with unequal phases. It requires distinct coordinates in each visit table. Use this extra check when counting differences.
* [Link](../studies/atlas-cohort/Frontier876/Link.lean) proves that the source was earlier on the same blank walk. [Index](../studies/atlas-cohort/Frontier876/Index.lean) checks that all logged targets correspond in order to the accepted plan, with the same certificates at the two times.

For a threshold on repeated uses, the [frequency extension](../studies/atlas-cohort/Frontier1124/Frequency.lean) packages these checks in `Certified`. Its plans consist of 256-move intervals following a proved 256-move opening. For a registered 16-move source, `Certified.frequent` guarantees at least the chosen number of disjoint targets. `Certified.replay` gives the complete blank prefix. Both follow from the supplied plan. The search for eligible sources is separate. See [examples and costs](../studies/atlas-cohort/FREQUENT.md).

Searching, proving the sources and checking intermediate operations all take time. Compare the total cost with direct replay on the same checkpoints. The [study verifier](../studies/atlas-cohort/verify_876.py) compiles the example above.
