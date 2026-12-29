# Atlas frontier classifications through positional lag 420

[Next 77 cases](FRONTIER576.md) · [Checkpoint reuse](REUSE.md) · [Lean results](Frontier420.lean) · [Proof schedule](Frontier420/Schedule.lean) · [Patch experiment](PATCH.md) · [Review](REVIEW420.md) · [Four priorities](PROGRESS.md)

**All 106 new primitive rules are flexible on their supplied panels.** Lean verifies the first 1,024 moves from blank for each. Numerical simulation matched every proposed entrance. To obtain these classifications from blank in Lean, the remaining walks and entrance checks still need proofs.

The 558 distinct frontier spellings through lag 420 now have 539 flexible and 19 rigid classifications under their individual entrance conditions. The combined periods account for 140,162 departures. No additional blank-start classification is claimed.

## Six visits can still leave a choice

Consider the primitive word [`LLLLLLRLLRRLRRLL`](Frontier/Atlas/LLLLLLRLLRRLRRLL.lean). Its supplied trajectory has least positional lag 332 and translation (−2, 2). Every sufficiently late site along the path is visited at least six times, and some receive exactly six visits over the entire path.

On a fresh site, the first six turns are left. The last two letters of the word are also left. Starting at phase 14 or 15, with phases numbered from zero, wraps around to the initial run of left turns and supplies exactly the same six choices. At the seventh turn the original phase supplies a right turn, while both alternatives still supply a left turn. The [Lean proof](Frontier420/Six.lean) enumerates the two nonzero starting phases for six turns and rules out all nonzero starting phases for seven.

This makes the minimum operationally significant. It is enough to alter starting phases on suitably chosen sites receiving six visits. By `Six.six_visits` and the [definition of `Classified.outcome` and `Flexible`](Frontier/Classification.lean), for any positive integer d there is a valid starting tape with the **same entire positional path** and least observational period 332d. A further compatible tape has no observational highway. These choices allow infinite initial support. The result is consistent with the equality of least lags for finitely painted starts in the [interoperability theorem](../../README.md). For the blank path these conclusions require the proposed entrance at move 4,568,840,808.

| Minimum visits to late sites | New rules |
| ---: | ---: |
| 1 | 64 |
| 2 | 27 |
| 3 | 12 |
| 4 | 2 |
| 6 | 1 |
| **Total** | **106** |

The [evidence](Frontier420/Batch01.lean) uses the [grouped visit theorem](../../docs/LeastTranslation.md#using-the-same-block-for-visit-counts). The minimum concerns departures over the whole walk, including possible visits represented by other translates of the period block.

## Selection and coverage

There are 111 frontier entries with 320 < p ≤ 420. Five rigid cases were already covered, one with lag 368 and four with lag 400. [The verifier](verify_420.py) selects all entries through 420 and subtracts the 452 earlier spellings without filtering on classification. It requires the result to match the 106 generated proofs in order. The roster includes 99 words of length 16 and seven of length 12. Counts use literal spellings, keeping related traces distinct.

Lean proves the ordered [partition](Frontier420/Coverage.lean), disjointness by spelling, the count of five earlier rigid cases in this interval and primitivity of the combined list. The [classification](Frontier/Classification.lean) explicitly includes the least positive positional lag, signed translation, late-site minimum and alternative-tape result. Catalogue completeness and agreement with the upstream data are checked computationally against the pinned files.

## How far the proofs reach

| Evidence for the 106 additions | Count |
| --- | ---: |
| Departures in the supplied periods | 38,710 |
| Moves proved in Lean from blank | 108,544 |
| Sum of proposed entrance clocks | 232,048,320,063 |
| Moves to the proposed entrances still requiring proof | **232,048,211,519** |
| Forward rays compared numerically | 11,984 |
| Ordered phase comparisons | 611,847 |
| Distinct sites compared, summed by spelling | 217,596 |

The recorded run simulated all 106 walks from blank, including the 108,544 proved moves. The default verification checks the stored receipts. Independent reproduction of every walk requires `--all-replays`. Their clocks range from 100,597,647 to 9,841,085,203. The [receipts](frontier420-replay.csv) record the pose, bounds of all writes, comparison counts and a digest of the final phase rectangle. Each comparison used the ordered ray sites exported by Lean. Deliberately changing a required phase led to rejection in every case. These checks give evidence for the proposed clocks. They do not certify an earliest onset or establish `Hit` in Lean.

[Each new proof](Frontier420/Extended.lean) starts with two 128-move dense segments. It lifts the resulting 16 × 16 tile into a 48 × 48 frame and checks three patches of 256 moves. The [longer example](Patch/LLRRRRLRRLRLRLRR.lean) replaces a previous 4,096-move proof with its extension to 16,384. The [patch report](PATCH.md) measures the effect of carrying unchanged tiles forward.

| Longest prefix retained | Spellings | Proved moves counted once |
| ---: | ---: | ---: |
| 256 | 296 | 75,776 |
| 512 | 135 | 69,120 |
| 1,024 | 106 | 108,544 |
| 16,384 | 1 | 16,384 |
| **Total** | **538** | **269,824** |

The combined schedule leaves 1,031,194,378,729 moves to the proposed entrances on those 538 executions. The [first 20 records](FRONTIER.md), one flexible and 19 rigid, are outside this sum. They have panel proofs and numerical receipts but no proved prefixes on this schedule.

## Reuse in Lean

Within the Lake study import `Frontier420.Audit` and use namespace `AtlasFrontier.Short.Through420`.

* `classified` and `flexible` give the panel result and the conditional implication for blank. `Six.six_visits` instantiates the classification on the example above.
* [`Extended.proof`](Frontier420/Extended.lean) produces a standard sparse segment. [`exact_seeds`, `exact_schedule` and `exact_plans`](Frontier420/Schedule.lean) link its seed, row and observation window to their original records.
* `resume_plan` starts the remaining proof from a checked state. The remaining premise includes later departure bounds, the endpoint pose and the required symbols. Its conclusion refers to the original blank walk.
* The [patch API](../../docs/PatchReplay.md) is available in the stand-alone library. Loading that library requires no Atlas data or study build.

## Reproduction

From the repository root, with the pinned Lean toolchain and Python 3.10 or later, run

```sh
python3 -B studies/atlas-cohort/verify_patch.py
python3 -B studies/atlas-cohort/verify_420.py --fresh --replay
python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv
```

The first command checks the long proof, frame conversion, negative tests and per-segment axiom dependencies. The second regenerates the 106 witnesses, checks source hashes and the guide example, compares all nine survey fields and all 538 scheduled lengths, and freshly replays the proof closure including the patch tests. It reconstructs 424 batch states and 49 long-walk states for a structural comparison with full snapshots. The independent Lean constructor must also reproduce each of the 360 supplied patches. The ledger covers the 4,880 illustrated survey spellings.

The numerical option `--replay` reruns the two shortest walks using a C++17 compiler. Substitute `--all-replays` for all 106 or `--tapes DIRECTORY` for saved `RULE.tape` files from [the walker](replay_frontier.cpp). Omit the numerical option to check the proof and stored summaries alone.

## Provenance

The [manifest](frontier420-sources.csv) pins the 106 MIT-licensed [Atlas certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases) by Liam Welsh. The adaptation qualifies the propagation import and moves two diagnostic commands into the audit. The results reuse existing trajectories and certificates. The argument draws on Atharva Jillhewar’s drift classes and Tim McNamara’s multicolour analysis. See [the general classification and attribution](../primitive-highways/Note.md), [data terms](../primitive-highways/survey/README.md#attribution), [credits](../../NOTICE.md) and [review record](REVIEW420.md).
