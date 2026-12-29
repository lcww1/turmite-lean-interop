# Atlas classifications through positional lag 3,884

[Lean census](Frontier3884.lean) · [Four onsets](THIRTEEN.md) · [Long control](MEGA8.md) · [Repacking](REPACK.md) · [Review](REVIEW3884.md) · [Four priorities](PROGRESS.md) · [Previous batch](FRONTIER3048.md)

All **11 new spellings** are primitive and flexible on their prepared panels. The conditional frontier now covers **869 of 886**, with 850 flexible cases and 19 rigid. A numerical replay from blank matched each proposed entrance. For the 11 new cases, the formal blank walks currently reach 524,288 moves each.

## What Lean proves

The [selection](generate_3884.py) takes every frontier row with 3,048 < *p* ≤ 3,884. The actual periods range from 3,164 to 3,884. Each word has 16 letters. The proofs account for 37,654 departures in these periods, bringing the cumulative count to 466,858. The [combined proof](Frontier3884/Verified.lean) gives both the prepared classification and the implication from a verified entrance on the blank walk.

[Flexibility](Frontier/Classification.lean) fixes the word, initial pose and entire position sequence. For every positive multiple of the least positional period there is a choice of initial tape making it the least observational period. Another choice gives no observational highway. The tapes may have infinite support.

## What is lost by grouping whole lines?

The [exact grouping](Frontier3884/Residue.lean) identifies sites that differ by an **integer multiple of the full displacement**. Collinearity alone may merge distinct classes. Among the 11 rules, nine have minimum late visit count one, one has two and one has three.

* `LLLLRLLLLLRLLRLR` has period 3,460 and drift (−18, 18). On *x* + *y* = 306 the occupied residues of *x* modulo 18 are 2, 3, 11 and 12, with counts 3, 4, 3 and 4. Their sum is 14. At the true minimum of three visits the alternative phases are 1, 5, 6 and 7. At 14 there are none. Lean proves that an alternative exists exactly through seven visits.
* `LRLRLRLRRRRRRRRR` has period 3,212 and drift (24, 0). Collapsing each horizontal line doubles the minimum from one to two. Every candidate L is followed by R, so the alternatives are **2, 4 and 6** in both tests.

These are two distinct failure modes for an approximate count. Eight counts increase. Seven alternative sets shrink, losing 40 of the 70 accepted (spelling, phase) pairs. Four sets become empty. A failed approximate test cannot establish rigidity. Across the 311 comparisons since lag 420, line grouping increases the minimum in 188 cases and loses all alternatives in 55.

For each positive phase offset, `all_visits` proves the agreement threshold for **any** number of visits. The distribution counts the longest initial string of identical turns.

| Length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Offsets out of 165 | 84 | 33 | 24 | 14 | 4 | 3 | 2 | 1 |

## From the blank start

The prefix frame covers [−136, 104) × [−88, 88) with four bits per cell. Each walk reaches 256, then 1,024, then every multiple of 1,024 up to 524,288. Four openings [transfer earlier computations](Frontier3884/Seeds.lean). The independent check compares all 5,643 complete snapshots.

| Scope | Proved moves | Still needed to reach the proposed clocks |
| --- | ---: | ---: |
| New 11 | 5,767,168 | 27,598,934,635 |
| [All 849 scheduled prefixes](Frontier3884/Schedule.lean) | 24,504,879 | 1,641,966,328,942 |

The [partition](Frontier3884/Coverage.lean) leaves 20 earlier cases outside the schedule. The [long control](MEGA8.md) contributes its latest endpoint once. Reusing the endpoint in a different proof or benchmark adds no moves. For each scheduled row, `resume_plan` specifies how to discharge the remaining obligation using a verified suffix and entrance check.

## Reproduction

Run from `studies/atlas-cohort` with Lean 4.37.1 and Python 3.10 or later.

```sh
python3 -B verify_thirteen.py
python3 -B verify_thirteen_all.py --fresh
python3 -B verify_repack.py
python3 -B benchmark_repack.py
python3 -B verify_mega8.py
python3 -B verify_3884.py --replay
```

[The verifier](verify_3884.py) regenerates the certificates, checks their source hashes and compares the Lean exports with the inventory and [numerical receipts](frontier3884-replay.csv). `--replay` recomputes the shortest two entrances. Substitute `--all-replays` for all 27,604,701,803 moves or `--tapes DIR` for a directory of saved `RULE.tape` endpoints. Add `--fresh` for kernel replay of the full proof closure. `verify_mega8.py --workers 5` can parallelize independent snapshot comparisons on larger machines.

Import `Frontier3884` for classifications, `Frontier3884.Residue` for visit and phase comparisons or `Frontier3884.Verified` for all schedule and continuation theorems. For the offline ledger, run `python3 -B progress.py /tmp/atlas3884.csv --tracker /tmp/atlas3884-viewer` with fresh paths. The default view shows the new 11 rows. Open a rule to compare its two visit minima and inspect each nonzero phase. The [separate diagram](THIRTEEN.md#explore-the-four-starts) illustrates the 13-letter theorem.

## Provenance

The [manifest](frontier3884-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation proofs](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The adaptation changes the import and relocates two axiom diagnostics. The trajectories, propagation certificates and survey predictions predate this verification. Full displacement grouping follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). The [13-letter study](THIRTEEN.md) credits McNamara’s rectangle test and finite-board census, and the Langton’s Ant Project for the earlier highway reports. See [the general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
