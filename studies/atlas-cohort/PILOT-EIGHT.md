# Five west exits in 8,388,608 moves

[Blank proof](PilotEight.lean) · [Frame bounds](PilotEight/Joined.lean) · [Schedule](ScheduleEight.lean) · [Verifier](verify_pilot_eight.py)

For `LLRRRLLLLLLRRLRL`, Lean extends the [first pilot](BRIDGE-TRIAL.md#starting-the-next-bridge-from-blank) from 1,048,576 to **8,388,608 moves from blank**. The ant now faces north at (−76, −86) and reads phase 7. The proof determines the entire lattice, including zeros outside the final 320 × 336 frame. A separate simulation counts 66,916 nonzero cells.

The [Atlas certificate by Liam Welsh](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) gives the period-172 candidate with drift (2, −2). **The blank classification remains open.** The [terminal proof](Bridge172/Suffix.lean) starts at a proposed state at 100,384,768 and covers 8,344 moves to the claimed entrance. The theorem `AtlasFrontier.PilotEight.prior_iff` reduces the missing equality to reaching precisely that state in **91,996,160 more moves**, or 5,615 blocks of 16,384. The [first clear cut](BRIDGE-COST.md) at 100,393,710 still depends on this equality.

## When must the frame grow?

The starting frame covers −80 through 79 horizontally and −96 through 79 vertically. Each enlargement adds one 16-cell tile along each edge. Every first exit below lands one square beyond the west edge, facing west.

| Layers added | Frame in cells | First landing outside | Position | Block endpoints needing exactly this many layers |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 160 × 176 | 1,289,317 | (−81, −48) | 14 |
| 1 | 192 × 208 | 2,352,177 | (−97, 40) | 65 |
| 2 | 224 × 240 | 3,936,457 | (−113, 50) | 97 |
| 3 | 256 × 272 | 6,157,549 | (−129, 6) | 135 |
| 4 | 288 × 304 | 8,292,045 | (−145, −10) | 131 |
| 5 | 320 × 336 | None through 8,388,608 | — | 6 |

A prefix of length *n* writes at clocks 0 through *n* − 1. The landing at *n* can lie outside the frame. For example, the old frame suffices through move 1,289,317. Move 1,289,318 needs a larger frame. [The first continuation](PilotEight/West.lean) proves the crossing, transports the full state unchanged and reaches 2,097,152 at (56, 8), facing north and reading 3.

[The reusable lemma](PilotEight/Profile.lean) `WestExit.horizon` applies to any word with a certified west exit. For this word, `profile` gives an exact test for every prefix through 8,388,608. The least sufficient layer count is the number of exits **strictly before** the prefix length.

For the 448 new block endpoints, `optimal` and `attained` prove that the smallest possible sum of dense tile capacities in this family is **116,092 slots**. Using the final frame throughout would require 188,160 slots. The difference of 72,068 slots (38.3%) measures only this dense capacity. The actual proof stores sparse tiles. The calculation makes no claim about runtime, file size or asymmetric frames.

## How the proofs fit together

The [generator](generate_pilot_eight.py) divides the extension into seven stages of 1,048,576 moves. Each stage starts from a complete snapshot. At every join, Lean checks definitional equality of the full state with the preceding endpoint. This lets researchers build stages independently and still derive a single walk from blank. The theorem `extends_pilot` also gives the continuation directly from the older checkpoint.

Splitting five of the 448 blocks at exits gives 453 pieces. Each uses [moving replay](../../TurmiteInterop/MovingReplay.lean) with kernel reduction at intervals of at most 1,024 moves. Across 7,173 intervals, the snapshots refer to nonempty tile values 1,473,516 times. Sharing equal tile values within each stage requires 50,156 definitions. The [verifier](verify_pilot_eight.py) checks each of the 453 starting snapshots against its predecessor.

| How the next piece starts | Pieces | What the checker compares |
| --- | ---: | --- |
| Same frame, same stage | 441 | The next theorem references the previous endpoint by name. |
| Independent stage | 7 | The pose and the complete keyed board agree, including 1,333 nonempty tile occurrences in total. This includes the [original pilot checkpoint](Pilot172/LLRRRLLLLLLRRLRL/Shared.lean). |
| Split at an exit | 5 | All 971 nonempty tile references retain their names at the new keys. The position and heading stay fixed. |

For example, the first split divides one block into 11,365 and 5,019 moves. All 109 nonempty tiles are reused. With one extra tile on each edge, a tile in column *i* and row *j* changes key from *i* + 10*j* to (*i* + 1) + 12(*j* + 1). [Lean checks this change of representation](PilotEight/West.lean) as an equality of the decoded infinite states.

[ScheduleEight](ScheduleEight.lean) replaces only zero-based index 93 in the [previous schedule](SchedulePilot.lean). All 866 records retain their windows. The completed control at index 238 retains its classification and visit theorem in the [typed export](ScheduleEightExport.lean). Scheduled prefixes now total 139,462,970 moves. The remaining 1,675,184,741,643 moves still count the terminal 8,344 pending the join.

## Reproduce the checks

Run from `studies/atlas-cohort` with the pinned Lean toolchain. The first command checks sources and numerical results only. The second builds the first continuation. The third checks the whole pilot. The last also imports the much larger [completed control](MEGA100.md).

```sh
python3 -B verify_pilot_eight.py --replay-only --forecast
LEAN_NUM_THREADS=2 lake build PilotEight.West
LEAN_NUM_THREADS=2 python3 -B verify_pilot_eight.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_eight.py
```

The [pilot checker](verify_pilot_eight.py) regenerates 468 files byte for byte. A separate flat-array walk compares all 7,185 snapshots at 7,174 distinct clocks, including both sides of every enlargement and the repeated stage boundaries. The final frame has SHA-256 `8a29903acd8a46996119437df2f5f3d61f70cf860d6eeb3dda3f7e98a8a8c720` when encoded as one byte per phase, with *x* increasing fastest, starting at (−160, −176).

The default Lean check builds all 472 pilot modules, audits 7,683 theorem dependencies and checks the [typed prefix export](PilotEightExport.lean). It runs an additional kernel replay on 22 modules, including both pieces at every crossing and the joins. Use `--all-modules` to repeat kernel replay on every pilot module. The [schedule checker](verify_schedule_eight.py) audits ten further theorems and compares the full previous and new exports with the single replacement.

**Numerical forecast only.** The next first exit occurs at 12,247,105, facing west at (−161, 84). One further layer, yielding 352 × 368 cells, suffices through 16,777,216 in simulation. The next proof can split at that exit and reuse the present endpoint.
