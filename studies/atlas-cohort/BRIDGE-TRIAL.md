# How much of a long bridge can we check separately?

[First trial](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990) · [Quarter definitions](BRIDGE-COST.md) · [Aggregate check](verify_bridge_join.py) · [Period-172 pilot](Pilot172.lean)

## Hosted quarters

On 31 December 2026 the [first hosted trial](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990) at commit `1321e52` used four independent Ubuntu jobs. Each [quarter](verify_bridge_blocks.py) covers 154 blocks, or 2,523,136 moves. Quarters 1 and 2 each contain a block split at a frame exit. The runner budget was 350 minutes per job with two Lean threads.

Times below are elapsed minutes within the quarter command. The first column of times ends when `Mega100.Shared` finishes. It includes all of that file’s prerequisites, including 17 older shared files. The next interval ends at Lake’s successful build, the last at the verifier’s final count. The measurements exclude checkout and toolchain installation.

| Quarter | Modules checked | Through shared build | Block build | Types and replay | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| [1](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990/job/163819157181) | 155 | 126.1 | 74.3 | 38.4 | 238.8 |
| [2](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990/job/163819157366) | 155 | 79.3 | 48.2 | 26.2 | 153.7 |
| [3](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990/job/163819157376) | 154 | 80.3 | 49.3 | 25.4 | 155.0 |
| [4](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990/job/163819158527) | 154 | 127.2 | 77.3 | 35.8 | 240.3 |

**All four quarters passed.** The [log extracts](bridge-hosted.jsonl) list the UTC timestamps and every replayed segment by its end clock. Sorting those clocks within each quarter gives exactly the partitions in [the verifier](verify_bridge_blocks.py). The jobs replayed 618 distinct modules covering all 616 blocks and 10,092,544 moves.

Together the commands took **787.8 runner-minutes**, with **240.35 minutes** from the start of the first command to the end of the last. Compilation through `Mega100.Shared` accounted for 412.9 runner-minutes, or 52.4%. Even this common dependency varied from 79.3 to 127.2 minutes. One run cannot isolate the effect of the quarter assignment from the differences between runners.

A separate [drift-lines job](https://github.com/lcww1/turmite-lean-interop/actions/runs/52914361990/job/163819157252) lost contact with its runner. The [next run](https://github.com/lcww1/turmite-lean-interop/actions/runs/52940183617) was in progress at 10:33 UTC. These times describe the first trial only.

A common producer would reduce duplicated compute. How much wall time it could save depends on artifact transfer and runner availability. Keep a clean build as a separate check. For a shared build, pin the toolchain, platform and exact input commit, verify the artifact hashes, and check each assigned block against its typed endpoints.

## Checking the joins

A passing quarter proves guarded transitions from specified states. The [original proof](Mega100/LLRRRRLRRLRLRLRR.lean) uses the earlier history, all 618 transitions and two changes of frame to reach 102,367,232. It reduces the final 8,203 moves to a walk from that state.

The [separate checker](verify_bridge_join.py) takes only the original tile definitions needed for three 16,384-move blocks and the final endpoint. It regenerates the full initial snapshot independently. The optional historical check matched **all 11 snapshots** to the full shared definitions in Lean. This includes the independently proposed starting board, both sides of each padding step and the endpoint at 102,367,232. The comparison took 1.51 seconds with cached imports. Building those imports is [much more expensive](BRIDGE-COST.md#the-cost-of-importing-the-checkpoints).

| Start | Old frame moves | Landing at first exit | New frame moves |
| ---: | ---: | --- | ---: |
| 92,274,688 | 16,384 | No frame change | 0 |
| 92,782,592 | 11,700 | (−58, 280) at 92,794,292 | 4,684 |
| 95,305,728 | 8,085 | (−313, 6) at 95,313,813 | 8,299 |

[`BridgeAnchors.cross`](BridgeAnchors.lean) verifies each local exit from its supplied start. The old frame contains all departures before the landing. The landing is outside, the padding preserves the entire state, and both pieces obey the same physical guard. These are local claims about the specific starting snapshots.

The checker uses the original three trees of segment compositions. It checks the ordering against the clock partition and supplies the five local proofs above. The 613 other segments appear as typed hypotheses, sharing one value at each unknown boundary. The segment from blank to the proposed first checkpoint is a separate hypothesis. Lean checks the resulting implication, including both absolute first-exit claims, the final state and the reduction to the 8,203-move walk. Only the [complete control](MEGA100.md) supplies the whole history.

On an M2 with one Lean thread and warm library imports, the five temporary modules totalled 3,422,434 bytes of Lean source. The same sources regenerated byte for byte. The trial verified 49,152 moves, both changes of frame and the conditional composition in **376.42 seconds** of module work. These times include command startup. They exclude prerequisite builds and proposal generation. Other jobs were active.

| Temporary module | Build and axiom checks (s) | Kernel replay (s) |
| --- | ---: | ---: |
| Selected snapshot definitions | 19.07 | 4.60 |
| First checkpoint block | 79.76 | 71.33 |
| North exit | 62.62 | 49.84 |
| West exit | 45.40 | 38.11 |
| Conditional composition | 2.13 | 3.56 |
| Total | 208.98 | 167.44 |

The composition itself took under six seconds. For routine changes, check these three blocks and the joins together. Use the four hosted quarters on demand and the full proof for releases.

## Starting the next bridge from blank

The next scheduled entrance by remaining cost is [LLRRRLLLLLLRRLRL](short-replay.csv#L95), with period 172 and displacement (2, −2) in [Liam Welsh’s Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean). The [new proof](Pilot172.lean) reaches **1,048,576** moves from blank. The ant faces north at (68, −48) and reads 5. The certificate determines every symbol on the lattice and bounds the preceding departures within a 160 × 176 frame. The [independent simulation](verify_pilot172.py) compares all 1,024 saved boards and counts 21,013 nonzero cells at the endpoint.

With one M2 thread and the library dependencies in place, building the shared data, 64 successive blocks and their combined proof took 24 min 02 s. The [pilot verifier](verify_pilot172.py) then took 19 min 34 s against the built modules. It regenerated the inputs, checked the boards and the typed export, audited 1,098 theorems and replayed all 67 new modules through `leanchecker`. Other jobs were active throughout the trial.

The [previous terminal proof](Bridge172/Suffix.lean) begins at a proposed state at 100,384,768. The new `prior_iff` identifies the remaining obligation exactly. From the new checkpoint the walk must reach that full state in **99,336,192 moves**, or 6,063 blocks. The terminal proof already covers the further 8,344 moves to 100,393,112. The blank classification and the claimed [first clear cut](Bridge172.lean) at 100,393,710 still depend on the missing bridge.

The [updated schedule](SchedulePilot.lean) replaces the old 256 moves at zero-based index 93. It preserves all 866 record and window pairings and the completed control at index 238. The net increase is 1,048,320 moves. Scheduled prefixes now total 132,122,938 moves. Reaching all the proposed entrance clocks still requires 1,675,192,081,675 moves. This accounting counts the terminal 8,344 moves as outstanding until the prefix joins the suffix.

Lean compiled the new schedule against cached imports and replayed its module with `leanchecker`. Its ten audited theorems use only standard axioms. The [typed export](SchedulePilotExport.lean) still requires the complete classification and visit theorem at index 238. Comparison with [the previous export](Schedule100Export.lean) and [the pilot export](Pilot172Export.lean) showed exactly one change. This local schedule check reused the existing proof of the 102-million-move control.

For the next pilot, the numerical walk first leaves the present frame to the west at (−81, −48) after 1,289,317 moves. Adding one 16-cell tile on each side covers the simulated departures through 2,097,152 moves. A useful next proof would certify that exit and the enlarged frame, reusing the present checkpoint. This projection is outside the proved prefix.

## Reproduction

Run from `studies/atlas-cohort`.

```bash
export LEAN_NUM_THREADS=1
python3 -B verify_bridge_join.py
python3 -B verify_pilot172.py
```

Use `verify_bridge_join.py --plan` to produce the temporary source hashes without running Lean. Add `--historical` instead to compare all 11 selected snapshots to the historical `Mega100.Shared` build. The pilot verifier checks only the new period-172 work and its imports. For the full 866-row schedule, `python3 -B verify_schedule_pilot.py` also requires the historical Control100 build.

The [Atlas provenance and credits](../../NOTICE.md) and [earlier timing study](BRIDGE-COST.md) apply here. The hosted and local checks use different hardware and different proof obligations.
