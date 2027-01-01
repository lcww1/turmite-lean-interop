# A witness at each start, or one for all starts?

[Study of the five-way peak](RESULTS-FIVE.md) · [464 intervals](shared-scan.csv) · [Code](scan_shared.py)

A clashing cell is the physical site on the **earlier** board in an unequal comparison. A given cell can appear at different copy indices for different lags. For each start, intersect the sets of clashing cells across all **interrupted** lags. A second intersection over starts asks for one fixed witness across time.

These are **numerical results** about the [102-word table of 762 interruptions](opposite-scan.csv). In this section a peak is a word’s maximum recorded number of simultaneous interruptions. We only include words with at least two at once.

| Selection | Words | Intervals with constant set of interrupted multipliers | Word–start pairs | Pairs with empty intersection |
|---|---:|---:|---:|---:|
| All overlaps | 45 | 464 | 158,224 | 7,824 |
| Peaks | 45 | 84 | 35,774 | 0 |

Among the 84 peak intervals, 79 have exactly one fixed witness and five have none. Among the 45 words, **28** have exactly one fixed witness across all their peak starts and **17** have none. The 7,824 empty intersections away from the peak occur on five words. All five belong to the 28 with a fixed witness across their peaks. These counts do not establish a general law for primitive rules.

## Three equal windows

[The subsequent proof from blank](RESULTS-TEN.md) confirms every row below. It also treats the initial waits separately and classifies all admissible multiples at every start on this translating tail. The larger multiword survey above remains numerical.

On `LLRRRLLRLRLLLRR`, take offsets from 9,620,165, with period 172 and drift (2, 2). Each line covers 78 starts. The first three windows are a period apart with the same interrupted multipliers. The last gives the recorded maximum.

| Offsets, end excluded | Multipliers | Unequal pairs | Shared cells at each start |
| --- | --- | ---: | --- |
| [266, 344) | 2–4 | 1,248 | None |
| [438, 516) | 2–4 | 1,326 | (106, −81) only |
| [610, 688) | 2–4 | 702 | (108, −79) only |
| [2,674, 2,752) | 5–14 | 9,126 | (132, −49) only |

[Direct simulation](contrast_ten.py) checks every clashing site in these 1,482 tests. It computes the two actual boards, enumerates the tight boxes and stops once both have moved east of all nonzero support. It does not check all other lags or certify a translation from blank. The [recorded peak](shared-scan.csv) for `LRLRLRRLLRRRL` is larger. Its 25 interrupted multipliers, 62–86, coincide in four intervals totalling 522 starts. In [5,536, 5,704) each start has a witness, yet none works throughout that interval. That walk needs a much longer blank replay to its proposed entrance at 81,813,319.

## Reproduction

Run the following in this directory.

```sh
python3 -B scan_shared.py
python3 -B contrast_ten.py
```

The [scanner](scan_shared.py) expands each [site record](opposite-runs.csv) at the lag spacing through its recorded depth. It checks the active multipliers against the earlier interval list at every event and reproduces the number of pairs at every lag. The CSV records offsets relative to the observation times in [gap-scan.csv](gap-scan.csv). The field `fixed` lists physical coordinates as `x:y` over the whole row. The field `no_common` counts individual starts with empty intersection. An empty list of fixed sites can occur even when this count is zero. The source intervals and site records come from the same [sweep](corner_sweep.cpp). Their agreement checks reconstruction. The four-window simulation is separate.
