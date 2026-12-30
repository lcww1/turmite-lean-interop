# A verified walk through 50,331,648 moves and an entrance inside a block

[Continuation](Mega48/LLRRRRLRRLRLRLRR.lean) · [Endpoint proofs](Mega48.lean) · [Small LR example](Mega48Handoff.lean) · [Previous endpoint](MEGA40.md) · [Progress](PROGRESS.md)

After **50,331,648 moves from blank**, `LLRRRRLRRLRLRLRR` is at **(24, −34), facing north**. Lean proves that **154,640 cells** have a nonzero phase at that instant. The independent walk counted 165,193 distinct departure sites. Of those sites, 10,553 had returned to phase zero.

The [resume theorem](Mega48/LLRRRRLRRLRLRLRR.lean) reduces the proposed entrance at 102,375,435 to **52,043,787 further moves** from the exact saved state. The entrance comparison remains open. A separate test below reaches an actual entrance for `LR` and checks how to stop between saved clocks.

## An entrance between checkpoints

[Handoff](Mega48Handoff.lean) is a small independent target. In namespace `AtlasFrontier.Handoff`, `remaining_iff` takes a verified segment and a window covering its replay frame. It reduces [the remaining obligation](Frontier/Resume.lean) to the endpoint pose and the finite list of phases queried by the frontier panel. A query outside the replay frame reads zero. Segment bounds justify every departure.

* `through_cut` evaluates that test at any clock within the terminal segment using [ReplayCut](../../TurmiteInterop/ReplayCut.lean).
* `entry` joins a blank prefix to the segment, then uses the window cutoff and a successful comparison to prove `Record.Hit`. The two frames may differ if the join states decode identically and the window covers both.
* `LR.classified` and `LR.rigid` recover the established rigid period 104. This exercise adds no row to the count of solved Atlas cases.

For `LR` the proof rechecks nine 1,024-move intervals using [existing sparse snapshots](Sparse/LR.lean) through 9,216. A further 879 moves reach the first landing outside the frame at 10,095. Cutting that block after **761 moves** reaches the actual entrance at **9,977**, at (15, 10) facing east. Cutting first at 9,966 leaves just eleven moves to the same state. The clocks 9,976 and 9,978 fail the test. Clearing the active mark at (15, 10) also fails, while clearing (0, 0) changes the tape and leaves the test true.

A regression test compares the entire recovered snapshot with the earlier terminal trie. The [dependency audit](verify_mega48.py) checks that the new rigidity proof uses only the nine saved sparse checkpoints and the panel inputs and cutoff from the two earlier LR namespaces. It excludes their terminal snapshots and entrance proofs.

Golly 5.0 independently ran the blank `LR` rule to clocks 9,216, 9,966, 9,976, 9,977, 9,978, 10,094 and 10,095. We encoded each RuleLoader result as a sparse snapshot and Lean checked exact equality of the position, heading and full trie. These endpoint checks cover only `LR`. They measure no visited history.

The long walk exercises the same eleven-move offset. The proposed entrance falls 8,203 moves into a 16,384-move block. [`Partial.from_blank`](Mega48.lean) proves the walk up to that offset in the last complete block here, reaching **(42, −187) facing east at 50,323,467**. Cutting the ninth 1,024-move segment and replaying its first eleven moves directly give the same state. The remaining 1,013 moves recover the next saved trie.

## Four exact frame horizons

Each old frame contains the first *n* departures exactly when *n* ≤ *t*. Landing outside at clock *t* is allowed. Another move would try to write there. Each [transfer](Continue/Bridge.lean) adds a strip one tile wide while preserving the entire decoded state.

| Old frame | First outside position | Clock *t* | Added side | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 448 × 432 | (−233, −78) | 42,387,201 | West | 769 + 255 |
| 464 × 432 | (−71, −217) | 45,744,242 | South | 114 + 910 |
| 464 × 448 | (−6, 216) | 48,122,856 | North | 1,000 + 24 |
| 464 × 464 | (−249, −56) | 48,223,425 | West | 193 + 831 |

## Endpoint encodings

At the final clock the extreme nonzero coordinates are *x* = −251 and 214, *y* = −220 and 216. The phase at (0, 0) is nine. [`possible`](Mega48.lean) proves that a rectangular frame admits an exact sparse encoding if and only if it spans these bounds and has at least four bits per phase.

| Constraint | Smallest dimensions | Lower-left origin |
| --- | --- | --- |
| Preserve the original 16 × 16 tile lattice | 480 × 464 | (−264, −232) |
| Allow the lattice to shift | 480 × 448 | 180 choices, 12 inside the replay frame |
| Allow partial boundary tiles | 466 × 437 | (−251, −220) |

The [compact encoding](Mega48/Compact.lean) takes origin (−264, −224), saving one row of tiles. Lean compares every row with the replay frame. [`minimal_endpoint`](Mega48.lean) also gives a concrete pruned encoding of the unique rectangle of area 203,642.

## Verification

From `studies/atlas-cohort` the first command checks the small example and replays its import closure. The second builds the long proof and checks the inputs, axioms and independent walk. The third replays the new modules against their imports. Set `LEAN_NUM_THREADS` according to memory. A full recheck of the historical import closure is much more expensive and available via `--fresh`.

```bash
python3 -B verify_mega48.py --handoff-only --fresh
LEAN_NUM_THREADS=2 python3 -B verify_mega48.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega48 Mega48Handoff
```

The [verifier](verify_mega48.py) regenerates the [certificate sources](generate_mega48.py), rejects 21 malformed schedules and checks that the final proof block imports independently. A second simulator keeps unreduced visit counts on an unbounded lattice from blank. Lean compares the resulting 8,245 complete snapshots at 8,240 distinct clocks, including both sides of the transfers and the compact endpoint. The test also checks six frame definitions.

## Checkpoint spacing

We retained the [previously measured policy](MEGA40.md#choosing-checkpoint-spacing) for this next 8,388,608-move stretch. Count one tile load at the first departure of each 1,024-move interval and another whenever the departure changes tile. Apply the quarter-spacing rule first. The second simulator checks the choices against all departures.

| Condition | Spacing | Original intervals |
| --- | ---: | ---: |
| At least 135 loads or 550 consecutive departures in one tile | 256 | 6 |
| At least 125 loads or 512 consecutive departures in one tile | 512 | 25 |
| Frame exit | Split at the exit | 4 |
| Otherwise | 1,024 | 8,157 |

The 8,239 direct segments are grouped into 516 independent blocks. Across 8,243 new aligned snapshots, 5,462,842 occupied tile slots share 59,223 new literals and 617 inherited values. Sharing reduces the snapshot expressions from 1,475,776,373 to 206,530,555 bytes (86.01%).

For all three schedules the generator retains each frame exit. These counts include every Lean source byte under `Mega48/`. Only the adaptive schedule was verified end to end.

| Schedule | Direct checks | Generated bytes |
| --- | ---: | ---: |
| 512 | 16,388 | 406,125,177 |
| 1,024 | 8,196 | 208,488,608 |
| Adaptive | 8,239 | 209,525,573 |

Compared with 1,024 moves between checkpoints, the 31 refinements add 43 direct checks and 1,036,965 source bytes (0.50%). They retain a 48.41% source saving relative to 512.

### Do the selected intervals save memory?

We [retested](benchmark_mega48.py) all 31 intervals selected by the existing thresholds. Each trial compiles a standalone 1,024-move proof and checks its compiled module with `leanchecker`. The shorter variants include their intermediate snapshots and proof joins. We rotated the spacing order, then repeated the trials in reverse, giving [136 measured runs](mega48-spacing.csv) on one Lean thread per process on the M5 Pro. Other work continued during the trials. The one-minute system load ranged from 20.9 to 25.7.

The table gives the median paired percentage change from a single 1,024-move proof. Each row compares the same interval within the same round. Elapsed time includes compilation and kernel replay.

| Intervals | Tested spacing | Pairs | Compiler peak | Replay peak | Elapsed time |
| --- | ---: | ---: | ---: | ---: | ---: |
| 25 chosen for halves | 512 | 50 | −7.06% | −11.49% | +2.70% |
| 6 chosen for quarters | 512 | 12 | −7.16% | −8.93% | +6.69% |
| 6 chosen for quarters | 256 | 12 | −10.99% | −14.06% | +16.56% |

**All 74 comparisons reduced both peak resident memory measurements.** Only 18 reduced elapsed time. On the six intervals chosen for quarters, going from 512 to 256 reduced median paired compiler and replay peaks a further 4.04% and 5.84%, at a 10.02% elapsed cost. The two rounds reuse the same inputs. This experiment measures individual proofs and gives no estimate of the best thresholds for a different trajectory.

Keep 1,024 as the default. On memory-constrained runs try halves first, then quarters if the extra memory saving matters. Retain exact frame exits at every spacing.

```bash
python3 -B benchmark_mega48.py
python3 -B benchmark_mega48.py --sizes
lake build Mega48.Shared
trials=$(mktemp)
lake env python3 -B benchmark_mega48.py --run > "$trials"
python3 -B benchmark_mega48.py --csv "$trials"
```
