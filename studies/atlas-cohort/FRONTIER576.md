# Atlas frontier classifications through positional lag 576

[Lean results](Frontier576.lean) · [Checkpoint reuse](REUSE.md) · [Review](REVIEW576.md) · [Four priorities](PROGRESS.md) · [Previous 106](FRONTIER420.md)

**All 77 additions are primitive and flexible on their supplied panels.** The combined frontier study now covers 635 of 886 spellings, with 616 flexible and 19 rigid. All 77 numerical entrance checks matched. Lean proves the first 2,048 blank moves of each new rule. **The blank-start classification of each still needs an entrance proof.**

Here “flexible” has a specific meaning. Fix the entire position sequence of a supplied walk of least positive translating lag *p*. For every positive integer *d*, some valid initial tape following those positions has least observational lag *pd*. Another has no observational highway. Alternative tapes may have infinite support. The result does not give different outcomes from one fixed blank tape. See [the precise quantifiers](Frontier/Classification.lean) and [the general argument](../primitive-highways/Note.md).

## Why residues matter

For `LLLLRLRRLLLLRLLL`, the positional lag is 512 and the drift is `(−4, 0)`. A copy of a departure can only reach points four horizontal units apart. On the line `y = −382`, the [kernel-checked counts](Frontier576/Verified.lean) for the 512 departures are

| Horizontal coordinate modulo 4 | 0 | 1 | 2 | 3 | Entire line |
| --- | ---: | ---: | ---: | ---: | ---: |
| Departures | 3 | 3 | 2 | 2 | 10 |

The minimum over all occupied displacement classes is **2**. The minimum after merging by line is **10**. A phase offset of one gives the same first two left turns as phase zero. No nonzero offset agrees through ten turns. The [rotation test and the actual flexible classification](Frontier576/Residue.lean) therefore illustrate what the coarser grouping loses.

The exact key identifies sites differing by an integer multiple of the **full** displacement. The diagnostic [line key](Frontier576/Lines.lean) uses only the determinant of displacement and position. It discards residue information. Both calculations use precisely the same departures at the same lag, with a lower bound for every occupied key and a witness attaining the minimum. [The minimum checker](../../TurmiteInterop/VisitCount.lean) enforces both conditions.

Across the 77 rules the exact minimum is one for 52 rules, two for 15, three for eight and four for two. The line minimum is larger in **50 of 77**. In **12 of 77**, the line-based rotation test returns false while the exact test returns true. These are counts of rules. The diagnostic changes only the grouping, and does not describe an error in the Atlas. It gives a useful regression test for implementations of the visit argument.

## What was checked

The [selection](generate_576.py) takes every remaining frontier entry with least positional lag strictly above 420 and at most 576. It uses no outcome filter. Three literal words have length 12 and 74 have length 16. [Python](verify_576.py) checks completeness against the pinned inventory by subtracting the earlier 558 spellings from the through-576 list and comparing all nine survey fields. [Lean](Frontier576.lean) proves the results, primitivity, totals and distinctness on explicit lists. Distinctness uses literal spellings, with no quotient by reflection or trace. Their combined periods contain 178,828 departures.

| New records only | Amount |
| --- | ---: |
| Period departures | 38,666 |
| Moves from blank to all proposed entrances | 137,842,873,482 |
| Blank moves proved in Lean | 157,696 |
| Moves still needed in the scheduled proofs | 137,842,715,786 |
| Forward rays | 10,725 |
| Ordered phase comparisons | 452,017 |
| Distinct sites, summed per rule | 165,729 |

The [C++ walker](replay_frontier.cpp) started from blank for every rule. The [checker](verify_frontier.py) compared the pose, bounds and required phases on the forward rays with Lean's export and reproduced all [77 receipts](frontier576-replay.csv). Altering a required phase failed for each rule. The entrance clocks range from 101,217,801 to 9,897,470,641. They are proposed observation times. The study makes no earliest-onset claim.

The [finite-window result](Frontier576/Windows.lean) proves all ray cutoffs. Establishing actual write bounds and readings along the unverified suffix remains necessary. The [prefix schedule](Frontier576/Schedule.lean) reuses earlier proofs, checks all 615 row and window associations and retains one longest prefix per word. Its [partition](Frontier576/Coverage.lean) separates the original 20 panel-only results. The [full ledger](PROGRESS.md) distinguishes these results from unconditional blank proofs.

## Reuse in Lean

Within this Lake study, import `Frontier576.Verified` and open `AtlasFrontier.Short.Through576`.

* `classified` and `flexible` give the unconditional conclusion on the prepared panel and the implication under `r.Hit` on the blank path. `Horizontal.actual` specializes this to the example.
* [`Extended.proof`](Frontier576/Extended.lean) builds an exact segment from blank. The first two 128-move checks use a 16 × 16 frame. The proof lifts this tile to the centre of a 48 × 48 frame, then checks seven intervals of 256 moves each. The last checkpoint is full.
* `resume_plan` takes the remaining bound, pose and phase evidence from the decoded prefix endpoint and returns a classification on the original blank path.
* [`available` and `least_payload`](Frontier576/Payload.lean) compare actual encodings. [`Longer.replay`](Frontier576/Planner.lean) proves a second encoding of an earlier walk to move 32,768. The [stand-alone library](../../docs/CheckpointReplay.md) provides the planner and soundness theorems without importing the study.

## Reproduction

From the repository root with the pinned Lean version, Python 3.10 or later and a C++17 compiler for the numerical walks, run

```sh
python3 -B studies/atlas-cohort/verify_reuse.py
python3 -B studies/atlas-cohort/verify_576.py --fresh --replay
python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer
```

Use a new CSV and viewer directory. The offline viewer includes a filterable table. Select an underlined rule to compare seven checkpoint costs, try other placements and see which choices meet the policy. The calculations leave the certificates and exports unchanged. The case CSV gives direct links and upstream hashes, per-checkpoint costs and the whole-line comparison. The ledger checks the crosswalk against all 4,880 illustrated spellings.

The verifier regenerates the proposed records, checks the original case hashes, compiles the [library example](../../docs/CheckpointReplay.md), audits axioms and compares 616 batch snapshots, all 55 selected patches and 65 long-walk states to independently reconstructed boards. It also checks every line minimum and both price series against independent cell grouping. `--fresh` replays the cumulative proof closure once. `--replay` simulates the two shortest new entrances. Use `--all-replays` for all 77 or `--tapes DIRECTORY` for saved `RULE.tape` outputs. Without a numerical option it checks stored summaries. Benchmark reproduction has [separate commands](REUSE.md#reproduction).

## Provenance

The [manifest](frontier576-sources.csv) pins the 77 MIT-licensed [Atlas certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases) by Liam Welsh. Only the propagation import and the placement of two axiom diagnostics change. The original Atlas and its contributors supply the trajectories and propagation evidence. The visit argument builds on Atharva Jillhewar’s displacement classes and Tim McNamara’s multicolour analysis. The contribution here is the verified application, the quantitative comparison of groupings and the replay work. See [attribution in the research note](../primitive-highways/Note.md), [survey credits and terms](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
