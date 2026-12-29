# Review record for lag 2,060 and the four onset times

29 December 2026 · [Research note](TWELVE.md) · [All lags](TWELVE-ALL.md) · [Frontier](FRONTIER2060.md) · [Progress](PROGRESS.md)

## Four onsets

The [fixed-lag verifier](verify_twelve.py) checked 63 declarations for unexpected axioms, all 14 complete replay snapshots and four packed panels. It rejected five corruptions. Independent counts reproduced the pinned Atlas trace and matched all 23 rays at the masked entrance. Tim McNamara’s pinned Python checker on the mirror rejected starts 0–222, accepted 223–296 and accepted the recorded witness at 384. The [attribution and conventions](TWELVE.md#prior-reports-and-mcnamaras-test) separate that finite comparison from the Lean theorem for arbitrary panels and all subsequent times.

The [extended verifier](verify_twelve_all.py) checked 13 declarations. A fresh kernel replay of `TwelveAll` including its imports passed on both Macs. The [main result](TwelveAll.lean#L110) gives four distinct threshold values for five properties. `valid_read` rules out an out-of-range lookup. `fixed_box` separately proves how large a panel must be to certify an entire cycle of starts at fixed coordinates.

Two read-only Claude Code CLI reviews (`claude-opus-5-5` with tools disabled) examined successive snapshots of the argument. Neither reviewer compiled code, inspected the complete dependency tree or performed a literature search. The first reviewed the fixed-lag proof and highlighted three points.

* Phase disagreements can be invisible to the turn sequence. The added turn theorem places that onset at 163.
* The first successful rectangle need not by itself imply success later. The [margin and delay proofs](Twelve/Delay.lean) supply the extra argument here.
* The first proof fixed the lag and drift. The [second proof](TWELVE-ALL.md) handles every possible earlier witness. The note maps the rectangle fields to the upstream criterion, including the unbounded blank strip.

The second review found no gap in the all-lag reduction. It recommended clarifying the existential witness, distinguishing the three panels, checking the bound on phase indices and testing whether the larger margin mattered. The final bound on indices and minimum common box were added after that review and checked in Lean. A full rectangle at lag 74 is available at every start from 223. No claim is made about rotated systems, arbitrary observation maps, or a rectangle at every multiple of 74.

## Frontier and control checks

An independent audit read the pinned Atlas Git objects and checked the 886-case inventory, all 19 source hashes and adaptations, 560 packed intervals and 35,300 departures. It counted occupied classes by shifting sites to a common exit from a bounding box. This agreed with the residue computation for each rule. The complete numerical campaign and all 19 altered-phase tests ran separately from the proof. For the single case whose saved prefix frame extended beyond the numerical window, the check required the enlarged union. The previous 24 saved tapes also passed without padding.

The M2 and M5 both built `Frontier2060.Verified` and passed the [189-declaration audit](verify_2060.py). They independently checked 2,451 complete snapshots, all 38 phase lists and 824 scheduled lengths. The M2 audited all 19 saved numerical tapes. The M5 separately resimulated the two shortest entrances at 105,618,673 and 108,945,890 moves.

The [control verifier](verify_mega2.py) passed 2,177 declaration checks and matched 2,058 snapshots at 2,053 times. It also exercised rejection of malformed plans and endpoint changes. The [sharing benchmark](MODULES.md) records 288 timed processes, with a separate proof comparison of all 68 snapshot occurrences in each distinct layout. The timing audit rejected 38 malformed tables. The quoted performance results apply to that experiment.

The isolated M5 build reused a cache through lag 1,662. `leanchecker --verbose` replayed **134 modules** against built imports, comprising 19 adapted cases, 43 modules under `Frontier2060` and 72 under `Mega2`. All 134 source digests matched the local versions. The [workflow](../../.github/workflows/check.yml) requests the larger cumulative `verify_2060.py --fresh --replay` check. The local split replay did not repeat the entire historical frontier in one fresh environment. The workflow has not run on GitHub for this local change.

## Tracker

The [ledger](progress.py), offline HTML and five annotated CSV exports matched byte for byte across the two Macs. Four older CSVs were unchanged. Browser tests checked all 19 filters and CSV row counts, all 63 illustrated start times for `LLLLLRRLLRLL`, the three previous onset illustrations, 1,102 phase inputs and 1,636 linked trajectory comparisons. Additional negative tests rejected 176 changes to phase tables, opening references, onset records, ray windows, poses, tapes and targets. Survey membership and the crosswalk between separate proof targets are checked computationally.

## Next candidates

Both rules below are prior volunteer reports, with poses and phases in the [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L116-L120). Using the mirrored spelling and south-positive coordinates as in [the twelve-letter comparison](verify_twelve.py), the same pinned upstream checker produced these **numerical leads**. Each test compared the independently simulated entire nonzero tape and pose one period later with the checker’s run.

| Atlas spelling | Lag | Starts failing (a) | Starts failing (b) | Accepted starts tested | McNamara’s sample |
| --- | ---: | ---: | ---: | --- | --- |
| LLLLLLRRRRR | 78 | 135 | 124 | 259–336, 428 | [428](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L945) |
| LLLLLLRLRLR | 82 | 172 | 87 | 259–340, 436 | [436](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L1161) |

Both first accepted departure boxes at 259 correspond to [2, 5] × [−1, 5] in the Atlas coordinates. Both paths also depart (1, 3) at 258. The phase pair at (1, −1) and its later translate is (1, 4) at the respective full onsets. These checks motivate a common proof. Neither rule is counted as proved from blank.
