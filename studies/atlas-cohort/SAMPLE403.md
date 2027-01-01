# Seventeen selected paths and a separate period-172 walk

[Typed census](Sample403.lean) · [15 ordinary periods](SHORT2500.md) · [Two long periods](SHORT2500WIDE.md) · [Ten simultaneous interruptions](RESULTS-TEN.md)

The [preselected list](next-2500000.csv) used the cost of reaching the observation onset and replaying one period. All nine flexible cases through 2.2 million moves and the next eight through 2.5 million are included. The rigid comparison at the bottom lies outside this range. The additional period-172 walk was selected separately.

| Selection | Walks | Moves through one observation period | Departures in those periods | First rectangle at observation onset | Four distinct onsets |
| --- | ---: | ---: | ---: | ---: | ---: |
| First nine | 9 | 19,201,928 | 863,682 | 0 | 7 |
| All seventeen | 17 | 38,108,862 | 872,446 | 2 | 13 |
| Extended sample | 403 | 192,252,144 | 1,380,082 | 85 | 207 |

The sample contains 398 short paths and five targeted examples. It concerns selected primitive flexible walks. It does not estimate frequencies in a population of random rules.

## Different kinds of delay

The two longest periods give different sample records. For `LLRLRRLLRLLLLLL` the wait from positional translation to repeating observations is **1,694 moves**. For `LRLRLRLRRRRRLLL` the wait from repeating observations to a passing rectangle is **9,404 moves**. Both attain the run bound, with 1,681 and 297 runs respectively. Across all 403 walks the run total is 10,330. The bound of 10,515 is reduced by 161 changes at the period boundary and 24 paired changes.

A lag can fail after an earlier pass while a different lag still works. [Exactly three](Sample403.lean) of the 403 walks lose **every** possible rectangle at some start after their first success. The new one, [`LLRLRLLLLRLRLR`](Short2500/Gap.lean), passes for 86 starts, then loses 132 starts and regains a rectangle at 2,261,729. The two predicted failure intervals include the initial wait of two starts. Only the second interval is an interruption. In contrast, the ten-way example always retains its lag-172 rectangle after observation onset.

## Why eight cells suffice

For `LLRLRRLLRLLLLLL` the displacement is (−420, 420). The least spatial period of the class counts along (−1, 1) divides 420. Each proper divisor of 420 divides at least one of 420/2, 420/3, 420/5 and 420/7. To exclude all of them it suffices to disprove those four shifts.

The [eight probes](Sample403/Eight.lean) lie in the certified departure hull. Each is its class’s only possible representative there. All eight phases begin at zero. By the [residue theorem](../../docs/VisitResidues.md), the following exit phases are the class counts modulo 15.

| Shift | Earlier cell | Shifted cell | Residues |
| ---: | --- | --- | --- |
| 210 | (−418, 356) | (−628, 566) | 2 and 0 |
| 140 | (−420, 380) | (−560, 520) | 11 and 12 |
| 84 | (−420, 392) | (−504, 476) | 11 and 10 |
| 60 | (−420, 494) | (−480, 554) | 11 and 9 |

The [conclusion](Sample403/Wide.lean) is exact for every shift. The counts repeat precisely at multiples of 420. The argument reuses the snapshots at 1,299,436 and 2,089,924. It avoids a second traversal of 790,488 departures in Lean.

## What the spatial screen establishes

For each sample member, [`spatial`](Sample403.lean) supplies the four positive periods for ordered movement, class counts, permissible phases and sites with a forced phase. Each divides its predecessor, and at least one adjacent pair is equal. This excludes three simultaneous strict reductions in these 403 walks. It leaves open two reductions on one walk.

For the separate screen of 92 candidates in [the earlier investigation](SHORT2000.md), 30 exclusions now hold from blank, 41 still require a specified entrance and 21 have other assumptions. Two previously conditional count cases were discharged, one by the [period-3,400 walk](Short2500/Trial.lean) and one using the eight cells above. The [updated partition](Sample403.lean) leaves 20 of the 85 count cases outside the direct and prepared lists. The other seven screen cases use an endpoint argument.

The [numerical spatial table](spatial403.csv) goes further. It finds 349 walks with no reduction and 23, 13 and 18 with just the first, second and third reduction respectively. For the 790,488-step period it finds 420 for ordered shifts and counts, 12 for both phase tests and 4 for the undirected edge drawing. Lean proves the count period here. The values 12 and 4 in this comparison are numerical.

### What the remaining 20 would cost

All [42 proposed comparisons](spatial-probes20.csv) on the 20 unresolved count cases still separate the two counts modulo their own word lengths. Five pairs include a count large enough to wrap. [Lean checks the arithmetic](Sample403/Pending.lean) and shows that proving just these residues on the real walks would suffice. The hypotheses about those walks are open.

The [cost table](spatial-cost20.csv) uses the recorded period rectangles to enumerate possible representatives in each class. For the 18 available short traces, the proposed probes need a total of **119 cells and 238 endpoint reads**, at most four cells per class. This estimate omits the cost of verifying the endpoint boards and the hull. Two large periods have no short trace here and their estimates are left blank.

The lowest replay cost is 4,394,916 moves for `LRLRLRRLLLRLRRRR`. Its two classes have four possible cells each. The next case, `LLLLRLLLRRLRRLLL`, needs 4,409,333 moves and just five cells across three classes. These are useful first tests for `Residue.grouped`.

## Reproduction

In `studies/atlas-cohort` run these commands. Importing the entire 403-path proof on a cold checkout is expensive. The [standalone library tests](../../docs/VisitResidues.md) are small.

```sh
export LEAN_NUM_THREADS=1
python3 -B explore_2500.py --output paths403.html
python3 -Bu verify_sample403.py --reader paths403.html --replay
python3 -B scan_spatial403.py | cmp - spatial403.csv
# With the Atlas checkout
python3 -B plan_residues.py --atlas /path/to/atlas/data | cmp - spatial-cost20.csv
```

The verifier checks the 25 exported fields for each entry, the 17 selected candidates and the nine pilots. It audits the new theorems and can replay the new modules against built imports. The spatial scanner reuses the 400-row numerical table by default. Add `--full` to simulate all 403 and `--atlas /path/to/atlas/data` for the independent edge-period comparison. The [Atlas snapshot](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) records the earlier trajectories. See the two component studies for the volunteer reports and McNamara’s criterion, and [NOTICE](../../NOTICE.md) for the visit-grouping sources.
