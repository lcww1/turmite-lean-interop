# Atlas frontier classifications through positional lag 320

[Next study through lag 420](FRONTIER420.md) · [Lean census](Frontier320.lean) · [Proofs of blank prefixes](Frontier320/Schedule.lean) · [Replay receipts](frontier320-replay.csv) · [Moving windows](MOVING.md) · [Progress](PROGRESS.md)

**All 135 additional primitive spellings are flexible on the supplied panels.** The blank-path classification of each still requires entrance at its specified clock. Independent numerical simulations matched all 135 proposed entrances. Lean verified the first 512 moves from blank for every new spelling.

The accumulated frontier has **452 distinct primitive spellings**, with 433 flexible and 19 rigid under their individual entrance conditions. The certified periods comprise 101,452 departures. The count of unconditional blank-start results across the survey remains 3,174.

## What flexibility means

Fix the path, including its initial portion. For each positive integer d there is a valid starting tape with this entire path and least observation period pd, where p is the least positive positional lag. Another compatible tape has no observational highway. These alternatives allow infinite initial support. The result is consistent with equality of the two least lags on finitely painted starting tapes, including blank.

The [proof](Frontier320.lean) establishes the signed translation, least lag and minimum number of visits to sufficiently late sites before applying the rotation criterion. The new periods account for 38,506 departures.

| Minimum visits | New spellings |
| ---: | ---: |
| 1 | 74 |
| 2 | 49 |
| 3 | 11 |
| 4 | 1 |
| **Total** | **135** |

The sole minimum-four example is [`LLLLRLLRRLLLLLLR`](Frontier/Atlas/LLLLRLLRRLLLLLLR.lean), with lag 320 and drift (2,−2). The first four turns also occur starting at zero-based offset 9. Thus four visits can leave a compatible phase choice even for a primitive rule. The [general classification](../primitive-highways/Note.md) explains the role of the late-site minimum and credits prior work.

## Selection and coverage

The pinned catalogue contains 141 frontier entries with 256 < p ≤ 320. Six already appear in the [rigid study](FRONTIER.md), one at lag 268, three at 272 and two at 320. The [selection check](verify_320.py) takes all entries through lag 320 and subtracts the earlier 317 spellings without filtering on outcome. It checks exact equality with the generated roster.

There are **447 entries through 320**. The full 452 also include one rigid entry at 368 and four at 400. Counting is by literal spelling. Neither shared traces nor symmetries merge rows. Lean proves distinctness, primitivity and the counts on its lists. Correspondence with upstream catalogue files and completeness relative to the illustrated survey are separate computational checks.

## How far the proofs reach from blank

Each [extended checkpoint](Frontier320/Extended.lean) reuses two 128-move dense segments in [−8,8)². The [tile conversion](../../TurmiteInterop/ReplayTile.lean) embeds the full saved state in [−24,24)². The [moving checker](../../TurmiteInterop/MovingReplay.lean) then proves 256 more moves and compares the complete tree, heading and location. The verifier also constructs a separate tiled encoding of each handover and checks all 135 against the lifted snapshot.

| New cases only | Coverage |
| --- | ---: |
| Blank simulations to the proposed entrance clocks | 269,760,778,950 moves |
| Forward rays | 12,630 |
| Comparisons in the exact order exported by Lean | 670,049 |
| Distinct queried sites, summed by word | 240,694 |
| Kernel-checked moves from blank | 69,120 |
| Suffix moves still to certify | **269,760,709,830** |

These clocks range from 105,225,277 to 9,747,692,990. No claim of earliest onset is made. The C++ walks include the checked prefixes. Their receipts contain the bounds of all writes and a digest of the final phase rectangle. The [comparison](verify_frontier.py) matched every required pose and ray reading and rejected a changed required phase in every case. Lean verifies the cutoffs that reduce ray agreement to a finite list. Bounds and readings from a simulation alone cannot establish the required facts about a mathematical trajectory.

## Reusing the proofs

Within this Lake study, import `Frontier320.Profile`. The relevant namespace is `AtlasFrontier.Short.Through320`.

* [`classified` and `flexible`](Frontier320.lean) apply directly to prepared panels and require `r.Hit` for the corresponding blank conclusion.
* [`exact_seeds`, `exact_schedule`, `paired` and `exact_plans`](Frontier320/Schedule.lean) align all endpoints with their original records and observation windows. Each `Prefix` includes a proof of its own walk from blank.
* [`resume_plan`](Frontier320/Schedule.lean) uses a record's longest checked prefix. Its [remaining premise](Frontier/Resume.lean) covers only later departures, final pose and required symbols at the proposed clock. The conclusion refers to the original blank path.
* [`loads_total`](Frontier320/Profile.lean) counts runs of departures on each active tile over the 135 extensions. [The experiment](MOVING.md) distinguishes these logical counts from time and memory measurements.

The schedule spans the 126, 171 and 135 batches. It replaces one earlier prefix for [`LLRRRRLRRLRLRLRR`](Moving/LLRRRRLRRLRLRLRR.lean) with a checked 4,096-move execution. This word has the shortest proposed blank entrance in the [171-case batch](FRONTIER256.md). The [original 20](FRONTIER.md) have panel proofs and numerical entrances only in this programme.

| Longest prefix | Spellings | Moves counted once |
| ---: | ---: | ---: |
| 256 | 296 | 75,776 |
| 512 | 135 | 69,120 |
| 4,096 | 1 | 4,096 |
| **Total** | **432** | **148,992** |

The formal [`horizons`](Frontier320/Schedule.lean) theorem gives 799,146,179,498 remaining moves across those 432 separate executions. The [ledger](progress.py) reads the individual lengths from Lean, checks against the numerical receipts and keeps every such row conditional.

## Reproduction

From the repository root with the pinned Lean toolchain, Python 3.10 or newer and a C++17 compiler for the numerical tests, run

```sh
python3 -B studies/atlas-cohort/verify_320.py --fresh --replay
python3 -B studies/atlas-cohort/verify_moving.py --fresh
python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv
```

The first command verifies original file hashes, regenerates witnesses and both sets of checkpoints, checks the guide example and axioms, compares nine survey fields and replays the proof closure. It also reruns the two shortest numerical walks. Omit `--replay` for a proof and receipt check only. Substitute `--all-replays` to repeat all 135 simulations serially, or `--tapes DIRECTORY` to check previously saved `RULE.tape` outputs of [the walker](replay_frontier.cpp). The second command verifies the two complete controls, negative tests and 4,096-move example. The last writes a new CSV covering all 4,880 survey rows.

## Provenance

The [source manifest](frontier320-sources.csv) pins 135 MIT-licensed [Atlas case files](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases) by Liam Welsh. Changes qualify the propagation import and move two diagnostic commands to the audit. The [frontier adaptation](FRONTIER.md#sources-and-selection), [survey data terms](../primitive-highways/survey/README.md#attribution) and [credits](../../NOTICE.md) apply. The visit argument draws on Atharva Jillhewar’s drift classes and Tim McNamara’s multicolour analysis. The new proofs classify and extend existing certificates. The [review record](REVIEW320.md) describes independent checks.
