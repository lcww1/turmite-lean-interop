# Checking the period-172 proof from blank

[Short note](RESULTS-TEN.md) · [Principal theorems](Ten.lean) · [Blank certificate](Ten/LLRRRLLRLRLLLRR.lean) · [Schedule](Ten/Schedule.lean)

Use the pinned Lean toolchain. From `studies/atlas-cohort`, build only the modules you need. The commands below use a single Lean worker. The first build includes 9,620,337 moves of replay, so allow time and several GiB of free space.

```sh
export LEAN_NUM_THREADS=1
lake build Ten Ten.Entry
python3 -Bu verify_ten.py --replay
python3 -B ten.py --output ten.html
```

For a separate numerical check of the board comparisons, run `python3 -B -c 'from ten import data, physical; physical(data())'`. Keep the four comparison CSV files beside the reader for the download links. The interface works offline.

```lean
import Ten
open AtlasFrontier.Ten
#check schedule
#check missing_exactly
#check every_failure_iff
#print axioms all_780
#print axioms peak_unbounded
#print axioms waits_change
#print axioms all_failures
```

## Where each statement comes from

1. [Segmented replay](Ten/Period172Replay.lean) assembles 4,705 segments in 74 bundles. [Entrance](Ten/Entrance.lean) connects the calculated board with the diagonal classifier. There is no entrance hypothesis in `Ten.clocks`. The [typed entry](Ten/Entry.lean) also supplies `Short16.Entry.clocks`, which allows arbitrary positive lags for the earliest clocks.
2. [Schedule](Ten/Schedule.lean) classifies all starts, lags and displacements. The last [CSV row](ten-schedule.csv) represents **every multiplier ≥ 25**. The [first-pass proof](Ten/Starts.lean) and `at_peak` separate waiting, passing and interruption. The [count proof](Ten/Count.lean) counts each multiplier once. There are 2,854 affected starts and 12,728 interrupted start–lag pairs.
3. The reusable [physical comparison lemma](GapTypes/Literal.lean) works for diagonal tails with either orientation. For this walk the untouched side satisfies *x − y* ≤ 187. No relevant mark lies east of column 136. [Regions](Ten/Regions.lean) bounds the possible witnesses between these lines and two rectangle edges. [Measures](Ten/Measures.lean) proves a physical site cannot occur in two different copies of one test. Sites can recur at different starts and lags.
4. [72 half-open intervals](ten-spans.csv) partition offsets 0–3,095. They keep the two relevant edges and interrupted lags fixed. [Each entry](Ten/Slices.lean) is checked by reduction. [Coverage](Ten/Summary.lean) proves the partition. [Totals](Ten/Totals.lean) expands the weighted sums into sums over individual starts. [Meaning](Ten/Meaning.lean) and `Ten.exact_pairs` tie the lists to actual board comparisons.
5. [Waiting](Ten/Waiting.lean) checks each candidate shared cell against multipliers still waiting. Before offset 172 multiplier 3 rules out every candidate. Afterwards the check suffices through 25. Increasing the multiplier beyond 25 preserves the cell’s inclusion in the original rectangle, and the partner is already east of column 136. The theorem `every_failure_iff` requires at least one interruption. It says nothing about vacuous intersections.
6. [All failures](Ten/Failures.lean) deals separately with the 242 starts that have only initial waits. Two failed multipliers suffice to prove absence at 56 starts. At the other 186, all failures have multiplier at least 25 and a single explicit cell works. The [six intervals](ten-failures.csv) come from the exported predicate. The final statement `all_failures` locates the six intervals exactly. The count in `no_cell_count` stops just before universal success.

## Reading the totals

The [7,793 representative rows](ten-sites.csv) record interval, multiplier, zero-based copy, earlier-board coordinates and both phases. Repeat each row for every start of its interval. One test may have many unequal pairs.

| Selection | Starts | Interrupted tests | Unequal comparisons |
| --- | ---: | ---: | ---: |
| One interrupted lag | 316 | 316 | 772 |
| At least two | 2,538 | 12,412 | 358,662 |
| All affected starts | 2,854 | 12,728 | 359,434 |
| Peak alone, included above | 78 | 780 | 9,126 |

By copy the total splits into 349,052, 10,304 and 78 in copies 0, 1 and 2. [No later copy contributes](Ten/Depth.lean). Initial waits are excluded from these counts.

## Verification scope

[The generator](generate_ten.py) reuses the shorter replay machinery. Run `python3 -B generate_ten.py --check` to regenerate the 95 replay files in memory. [The census proposal](generate_ten_census.py) uses an earlier scan. Lean checks it against the computed board. [The verifier](verify_ten.py) checks 9,538 declarations for nonstandard axioms, compares the four CSV exports byte for byte and runs a separate Python simulation from blank. The simulation compares full boxes for all 12,728 interrupted tests and makes 92,528 extra physical comparisons for the waiting-lag argument. It also checks 298 full rectangles at the 242 starts with initial waits alone. It uses the supplied schedule to select tests. Lean establishes the infinite quantifiers.

`--replay` runs LeanChecker on the analysis and joins using their built imports. The 16 snapshot files and 74 large segment modules use their Lake builds. `--replay-all` also rechecks these 90 modules, at substantial additional cost. Neither option repeats the entire historical dependency tree.
