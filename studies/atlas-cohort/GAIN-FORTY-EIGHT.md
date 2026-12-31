# LLRRLLR through 50,331,648 moves

[Lean entry point](GainFortyEight.lean) · [Record log](#what-the-summary-answers) · [Reusable scan](GainFortyEight/Scan.lean) · [Previous checkpoint](GAIN-FORTY.md)

The blank run reaches **(16, 12) facing south** after 50,331,648 moves. Its western history takes **55 timed points** to summarise exactly for all prefixes. A summary for any single prefix needs at most **nine sites**. The proposed highway entrance at 80,669,075 remains open.

## What the summary answers

For a prefix of *n* moves, did the ant depart from any site with x ≤ *a* and y ≥ *b*, where *a* ≤ −169? The ledger below answers yes if it has an entry (*t*, x, y) with *t* < *n*, x ≤ *a* and y ≥ *b*. An arrival at the end of the prefix counts only on the next move.

[Lean proves](GainFortyEight.lean) this equivalence for every such query and every prefix through 50,331,648. A record is a western departure with no earlier departure at least as far north and west. The first three [previously verified records](GAIN-FORTY.md) remain indispensable. The new 52 begin at 42,081,990 with (−169, 45) and end at 43,190,867 with (−178, 43). Even an exact competing list allowed to use artificial times and points must contain all 55 records. This lower bound concerns lists with the stated query semantics.

The [scan](GainFortyEight/Scan.lean) starts from the previous proof at 42,074,112. A simulator proposes times and points. Each [stage](GainFortyEight/Chain.lean) checks that a proposed record is the actual head at its start and that every western departure up to the next stage is explained by an entry already available. A future entry cannot justify a departure. Separately, no entry is explained by a strictly earlier one. The 8,257,536 new moves are split into 4,084 checked intervals in 556 blocks and 53 stages.

<details>
<summary>All 55 records and the number of sites needed immediately after each departure</summary>

| Time | x | y | Sites |
|---:|---:|---:|---:|
| 41,914,193 | −169 | 42 | 1 |
| 42,023,453 | −169 | 44 | 1 |
| 42,054,927 | −170 | 43 | 2 |
| 42,081,990 | −169 | 45 | 2 |
| 42,081,991 | −170 | 45 | 1 |
| 42,082,021 | −169 | 48 | 2 |
| 42,082,033 | −171 | 44 | 3 |
| 42,082,495 | −172 | 1 | 4 |
| 42,155,753 | −169 | 50 | 4 |
| 42,155,779 | −170 | 49 | 4 |
| 42,155,789 | −171 | 46 | 4 |
| 42,155,803 | −172 | 45 | 4 |
| 42,155,858 | −169 | 51 | 4 |
| 42,155,859 | −170 | 51 | 3 |
| 42,155,885 | −169 | 52 | 4 |
| 42,155,956 | −172 | 46 | 3 |
| 42,155,957 | −173 | 46 | 3 |
| 42,194,457 | −171 | 50 | 4 |
| 42,194,523 | −172 | 47 | 5 |
| 42,194,539 | −174 | 43 | 6 |
| 42,229,394 | −173 | 47 | 5 |
| 42,229,395 | −174 | 47 | 4 |
| 42,229,468 | −172 | 48 | 5 |
| 42,229,469 | −173 | 48 | 5 |
| 42,229,488 | −174 | 48 | 4 |
| 42,229,489 | −175 | 48 | 4 |
| 43,109,465 | −169 | 78 | 4 |
| 43,122,157 | −169 | 80 | 4 |
| 43,122,223 | −170 | 79 | 4 |
| 43,124,793 | −171 | 52 | 4 |
| 43,124,807 | −172 | 51 | 5 |
| 43,124,814 | −173 | 49 | 6 |
| 43,124,815 | −174 | 49 | 6 |
| 43,125,958 | −175 | 49 | 5 |
| 43,125,959 | −176 | 49 | 5 |
| 43,126,380 | −172 | 52 | 4 |
| 43,126,381 | −173 | 52 | 4 |
| 43,126,417 | −171 | 54 | 5 |
| 43,126,487 | −172 | 53 | 6 |
| 43,126,553 | −177 | 42 | 7 |
| 43,159,916 | −174 | 50 | 8 |
| 43,159,917 | −175 | 50 | 8 |
| 43,159,925 | −177 | 48 | 8 |
| 43,159,975 | −174 | 51 | 9 |
| 43,160,048 | −174 | 52 | 8 |
| 43,160,049 | −175 | 52 | 7 |
| 43,190,477 | −169 | 84 | 7 |
| 43,190,487 | −170 | 81 | 7 |
| 43,190,501 | −171 | 80 | 7 |
| 43,190,787 | −172 | 55 | 7 |
| 43,190,813 | −173 | 54 | 8 |
| 43,190,819 | −174 | 53 | 9 |
| 43,190,844 | −176 | 50 | 9 |
| 43,190,845 | −177 | 50 | 8 |
| 43,190,867 | −178 | 43 | 9 |

</details>

## Why nine sites suffice

For a single prefix, discard later entries and then discard every remaining point dominated by another. The [fixed-prefix theorem](GainFortyEight/Fixed.lean) proves that every retained point must appear even in a competing list of artificial sites. The list only changes immediately after a record departure, so checking zero and the 55 successor times suffices.

[Exactly these ranges](GainFortyEight/Profile.lean) require nine points, with both endpoints included.

| First prefix length | Last prefix length |
|---:|---:|
| 43,159,976 | 43,160,048 |
| 43,190,820 | 43,190,845 |
| 43,190,868 | 50,331,648 |

Throughout the last range, the nine sites in west-to-east order are (−178, 43), (−177, 50), (−175, 52), (−174, 53), (−173, 54), (−172, 55), (−171, 80), (−170, 81) and (−169, 84).

The northernmost western departure first occurs at (−169, 84) at time 43,190,477. Every cell with x ≤ −169 and y ≥ 85 stays blank throughout the verified prefix. This covers the western part of the [37-cell approach test](GAIN-TWENTY-FOUR.md). Looking only at the final tape would miss visits whose phases wrapped back to zero.

## Space and continuation

The [guarded checker](GainFortyEight/Threshold.lean) still needs the same 23 tile additions to the original grid. At the endpoint its exact requirements are six extra columns on each side, six rows below, five above, at least three bits per cell and a record cutoff of at least 43,190,867. The cutoff can be chosen independently of the storage layout.

The [endpoint](GainFortyEight/Population.lean) has 91,119 nonzero phases. Its [tight bounds](GainFortyEight/Layout.lean) are x = −178…189 and y = −187…175. The minimum whole-tile rectangle is 368 × 368 with just six possible origins. Two, (−178, −188) and (−178, −187), keep all 37 probes in one tile. Both can grow by one tile on each side to cover the predicted approach rectangle. That future containment remains a numerical prediction.

The full-state comparison at 80,668,928 still needs 30,337,280 moves. Alternatively, the guarded partial test at 80,669,013 needs 30,337,365 moves, or the entrance masks at 80,669,075 need 30,337,427. Each is a sufficient condition for the proposed onsets. None is discharged by this prefix.

## Reproduction

From this directory, build the general results separately or run the full audit.

```sh
lake build GainFortyEight.Scan GainFortyEight.Fixed
python3 -B verify_gain_forty_eight.py --forecast
```

The [audit](verify_gain_forty_eight.py) regenerates the sources, builds the target, checks theorem axioms, recomputes the records with a single-cell simulator and compares seven complete endpoint tapes against C++ replay. Optional arguments include `--atlas PATH` for the pinned CSV, `--golly DIR` for `DIR/run-<clock>/state.json` and `--fresh` for a fresh kernel replay of the dependency closure.

Golly 5.0 continued from the previous endpoint. Swift from blank agreed on all six new checkpoints, including both sides of the last record. These comparisons concern the head and tape. The history is verified separately in Lean. Numerically there were 4,118 western departures. With `--forecast`, the simulation predicts a northward frame exit at 53,490,032, 86 records through 58,720,256 and exactly one departure with x ≤ −169 and y ≥ 90 in that longer prefix, at (−169, 90) at time 58,337,301.
