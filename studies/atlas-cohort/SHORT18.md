# Two waits between positional translation and a passing rectangle

[First nine](Short18/Pilot.lean) · [All eighteen](short18-verified.csv) · [215 short paths](Short18/Flexible.lean) · [218-path census](Short18.lean) · [Separate rigid path](rigid18-verified.csv) · [Audit](verify_short18.py)

For [LLRLRLLLRLLLLLL](Short18/LLRLRLLLRLLLLLL.lean), the ant’s positions start translating at move 144,909. Its pose and relative turns follow one move later. It takes **413 moves** from positional translation to get translating observations, then **368 more** to pass [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). Each wait fits inside the 428-move period. Together they take 781 moves.

An observation records the departure cell, incoming heading and symbol before the write. Let *A* be the first time positions translate, *T* the first time full observations translate and *B* the first start that passes the rectangle test at **any positive lag**. All times count moves of one ant starting north on a blank board. The two waits are *T − A* and *B − T*. Write *p* for the least position period.

## How often do the two waits add up to more than a period?

In the [218 verified flexible paths](Short18.lean), **30** have *B − A > p*. The theorem `stages` divides the 30 into three groups.

| Condition | Paths | Detail |
| --- | ---: | --- |
| *T − A > p* | 5 | The second wait is at most one move in all five. |
| *B − T > p* | 14 | The first wait fits inside a period. |
| Both waits are at most *p* but their sum exceeds *p* | 11 | The 428-move example belongs here. |

Exactly three paths have **both** waits longer than half a period. The theorem `both_long` identifies the words and the two waits.

| Rule | *p* | *T − A* | *B − T* |
| --- | ---: | ---: | ---: |
| [LRLLRLRRLLLRRRL](Short25/LRLLRLRRLLLRRRL.lean) | 204 | 200 | 305 |
| [LRRLRLRLLLRRRRR](Short16/LRRLRLRLLLRRRRR.lean) | 120 | 69 | 88 |
| [LLRLRLLLRLLLLLL](Short18/LLRLRLLLRLLLLLL.lean) | 428 | 413 | 368 |

The largest waits in this sample occur on different primitive rules of length 15. [LLLLLLLRRLLRRRL](Short18/LLLLLLLRRLLRRRL.lean) has the longest first wait at 1,179 moves and passes as soon as its observations translate. [LLRRRLRRRLRLLLL](Short30/LLRRRLRRRLRLLLL.lean) waits just one move for observations and then 8,418 moves for a passing rectangle. The theorem `extrema` checks both maxima and uniqueness. These are sample statistics. The sample includes 215 paths selected by replay length and three targeted examples.

The first passing start need not be permanent. [LLRRRLRLRRLLLR](SHORT16.md) remains the only path among the 218 with a failure after its first success when any positive lag is allowed. [Fixed-lag tests](GAP726.md) ask a different question.

## The next eighteen proofs from blank

The [roster](next-19.csv) uses *T + p* as the replay length. We checked the first nine through 150,000 before the remaining nine through 175,000. Four distinct clocks means that position, pose or relative turn, observation and first rectangle all have different onsets.

| Flexible sample | Prefix moves | Periods summed | Four distinct clocks | Rectangle at T | Delay above p | Runs | Bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 9 | 1,227,884 | 6,364 | 4 | 3 | 0 | 141 | 145 |
| Next 9 | 1,490,104 | 6,108 | 2 | 2 | 0 | 121 | 125 |
| All 18 | 2,717,988 | 12,472 | 6 | 5 | 0 | 262 | 270 |
| With the previous 197 | 8,510,467 | 166,536 | 111 | 44 | 14 | 3,734 | 3,835 |
| Including the three targeted paths | 13,059,367 | 166,936 | 112 | 45 | 14 | 3,749 | 3,854 |

A run groups successive starts with the same tight rectangle around one period of departure cells. None of the 12,472 slides in the new group simultaneously loses and gains an edge. Eight final slides change the rectangle, accounting for the entire difference between 270 and 262 in the [edge identity](Short38/Edges.lean). The theorem [`no_pairs`](Short18/Flexible.lean) reuses that identity whenever the last slide accounts for the whole difference. The [two targeted final slides](WRAP-CASES.md) remain the only paired final slides in the 218.

Two of the new paths, [LLLLLRRRLLL](Short18/LLLLLRRRLLL.lean) and [LLRLRRLLLLLLRL](Short18/LLRLRRLLLLLLRL.lean), supply the blank starts for the [opposite-corner comparison](Opposite.lean). Both move by (−2,2) per least period.

The separate [rigid word LLRRLRRLRLR](Short18/Rigid.lean) takes 1,637,015 moves through *T + p*. Its blank clocks are 1,636,890, 1,636,891, 1,636,907 and 1,637,000. The minimum visit count is two. No nonzero rotation agrees on the initial LL. By the [rigidity theorem](Short26/Rigidity.lean), every valid board following the entire blank position sequence eventually repeats observations with least lag 108 and drift (0,2).

## Reproduction

Run in `studies/atlas-cohort`. The pilot checks the first nine. The default checks the eighteen flexible additions, the rigid path and the export of all 215 prefix-selected records. The combined audit checks every field in the 218-record export against the earlier and new CSVs.

```sh
export LEAN_NUM_THREADS=2
python3 -B verify_short18.py --pilot
python3 -B verify_short18.py
python3 -B verify_short18.py --combined
lake env leanchecker --verbose Short18
```

Add `--atlas PATH` to check against the pinned [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv), the source of trajectory proposals and historical credits. Add `--fresh` to replay imported dependencies. With `--decider CHECKOUT`, McNamara’s archived checker agreed on all 4,110 base-lag tests across the nineteen new paths and their mirrors. The Lean proofs supply the lower bounds over every positive lag.

An independent check used Golly 5.0 RuleLoader and the Swift CPU for [LRLRRLRR](Short18/LRLRRLRR.lean), the only new word within the bridge’s eight-letter limit. Starting from blank, both matched all 136 certified snapshots, including heading and the complete substrate. At move 129,338 the ant faces north at (29,43), with 5,459 nonzero cells. Golly supplied no visit history. Use `--golly DIR` to compare canonical bridge files under `DIR/run-<step>/state.json`. The last state has SHA-256 `2cd1e5bf6037ac68946d30eb527be88690b508c3225fef8c1db6a9bbbb61b36d`.

```lean
import Short18
import Short18.Rigid

open AtlasFrontier.Short18

#check permanent
#check no_pairs
#check extrema
#check stages
#check both_long
#check only_gap
#check LLRRLRRLRLR.clocks
```
