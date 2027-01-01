# LLRRLLR through 75,497,472 moves

[Lean entry point](GainSeventyTwo.lean) · [Departure log](#counting-the-probe-departures) · [Edge argument](#why-at-least-188-more-probe-departures-are-necessary) · [Record table](#the-192-records) · [Previous checkpoint](GAIN-SIXTY-FOUR.md)

The blank orbit reaches **(2, −18) facing south** at 75,497,472. During these 8,388,608 additional moves the ant departs from the 37 approach probes **36 more times**. This resolves two ambiguities in the earlier forecast. A list of timed records can miss a return, and a phase can hide a whole cycle of visits. The remaining 5,171,541 moves to the proposed approach test are open.

## Counting the probe departures

All times count moves from blank. A prefix of length *n* includes departures at times strictly below *n*. The first return to (−169, 90) at **71,220,625** leaves no new northwest record. The earlier occurrence at 58,337,301 already answers every quadrant query that this return could satisfy.

The [guarded replay](GainSeventyTwo/Eligibility.lean) isolates each proposed departure in the corner x ≤ −169, y ≥ 90 in a one-move stage. The head at its start must agree with the proposed entry. The guard excludes all unlisted departures there. The [history proof](GainSeventyTwo/History.lean) converts that exact log into visit counts for every prefix. Among the 31 fixed probes, twelve have been visited. The table gives cumulative departures from blank.

| y | x = −173 | −172 | −171 | −170 | −169 |
|---:|---:|---:|---:|---:|---:|
| 92 | 0 | 0 | 1 | 1 | 1 |
| 91 | 0 | 1 | 2 | 4 | 4 |
| 90 | 1 | 2 | 6 | **7** | **7** |

The highlighted sites each have phase zero. At all other probes, phase zero still means no visits. The six variable probes lie in the adjacent column x = −168 at heights 94 through 99. To exclude even earlier hidden visits there, descend from the top of the replay frame. The entire column above and including height 94 has final phase zero. The west neighbour of each site is forbidden, and the induction hypothesis excludes use of its north edge. In that corner every visit must turn the same way because the incoming axis is fixed by checkerboard parity. A complete cycle of LLRRLLR would contain both turns, so each count is zero. The [corner lemma](GainSeventyTwo/Flux.lean) works for any turn word with the stated checkerboard convention.

## Why at least 188 more probe departures are necessary

The proposed test at 80,669,013 requires a west-facing head at (−169, 100), the departure guard throughout the approach, 31 fixed phases and a right-turn phase at each of six further probes. The table below gives lower bounds on further departures **conditional on passing this test**. The last column includes two visits per right-turn probe throughout.

| Constraint | Fixed probes | All probes |
|---|---:|---:|
| Phases alone | 78 | 90 |
| Shared edges | 155 | 167 |
| Turns at two sites and shared edges | **176** | **188** |

Each visit uses one horizontal and one vertical edge. Away from the endpoints, both ends of an edge count the same uses. The guard forbids a neighbour immediately west of each sampled row and immediately north of each sampled column. Starting with zero there, subtract the preceding edge count from the site count modulo seven. This determines the next edge residue. For each site, add the two least horizontal edge residues and likewise the two vertical ones. The larger sum bounds the site count from below. These [31 bounds](GainSeventyTwo/Demand.lean) sum to 155. All are positive, even at sites with zero required phase change.

A further constraint concerns the cells entered horizontally. A right turn uses exactly one of the west and north edges, a left turn either both or neither. Write *W* and *N* for their counts, *k* for the site count and *R* for right turns during those visits. Then *R* ≤ *W* + *N*, *N* ≤ *W* + *R*, *W* + *N* + *R* ≤ 2*k*, and *W* + *N* has the same parity as *R*.

Apply these rules to five adjacent cells.

| Site | Edge lower bound | Further visits modulo 7 |
|---|---:|---:|
| A = (−172, 90) | 9 | 2 |
| B = (−171, 90) | 6 | 6 |
| C = (−170, 90) | 8 | 1 |
| D = (−169, 90) | 6 | 6 |
| E = (−169, 91) | 9 | 2 |

At B the west and north residues are both six. Six visits include three right turns, violating the second inequality. At D the residues are one and five. Six visits would include just two right turns and violate the first inequality. Both sites therefore need at least thirteen visits.

Suppose the five counts were now 9, 13, 8, 13 and 9. The edge AB would have six uses, so BC would have seven and CD one. The edge DE would have five by its residue and the upper bound of nine at E. At D this gives *W* + *N* = 6, incompatible with five right turns. Thus at least one more seven-visit cycle is necessary in the group. [Lean verifies this step](GainSeventyTwo/Surcharge.lean) and the resulting sum of 59 here plus 117 elsewhere. Adding twelve for the other six probes gives **188**. This is a necessary bound, with no assertion that equality can be attained.

The lower bound also determines the individual counts if the total stays at or below 194. After reserving twelve departures for the variable probes, the 31 fixed counts can sum to at most 182. They are congruent in total to 78 modulo seven. The only possible sum in 176…182 is therefore **176**. Equality forces all 26 sites outside the group to take their edge minima. The group must use 59 departures and the edge and turn constraints above force **9, 13, 15, 13, 9** at A through E. The [uniqueness theorem](GainSeventyTwo/Continuation.lean) is conditional on both a successful test and the cap. The forecast compares each of the 31 predicted counts to this forced vector.

## The 192 records

For any prefix and query x ≤ *a*, y ≥ *b* with *a* ≤ −169, scan only the entries below whose time lies in the prefix. An exact timed index for every prefix must contain all 192 records, including 68 new ones. For a single prefix, discard points dominated by others. The [minimum remaining size](GainSeventyTwo/Profile.lean) reaches **18** exactly for lengths 71,252,644 through 71,331,190, a span of 78,547 moves. After the last record at 71,479,979 the size is 14.

The [incremental checker](GainSeventyTwo/Incremental.lean) retains just the undominated points. Each new record removes the points it dominates and joins the remaining list. The theorem `Incremental.certify` proves that a successful scan gives the original all-prefix specification and the exact interval of peak sizes. It can be reused for any record log with a single bounded peak interval.

<details>
<summary>All records and the minimum number of sites immediately after each departure</summary>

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
| 53,498,645 | −169 | 86 | 9 |
| 53,551,446 | −171 | 81 | 8 |
| 53,551,447 | −172 | 81 | 7 |
| 53,552,103 | −178 | 49 | 7 |
| 53,552,137 | −179 | 44 | 8 |
| 58,173,327 | −170 | 85 | 9 |
| 58,173,337 | −171 | 82 | 10 |
| 58,206,765 | −173 | 58 | 10 |
| 58,206,775 | −174 | 55 | 10 |
| 58,206,781 | −175 | 54 | 10 |
| 58,206,787 | −176 | 53 | 11 |
| 58,206,899 | −180 | 43 | 12 |
| 58,252,444 | −170 | 86 | 11 |
| 58,252,445 | −171 | 86 | 10 |
| 58,252,493 | −169 | 88 | 11 |
| 58,253,333 | −177 | 52 | 11 |
| 58,253,343 | −178 | 51 | 11 |
| 58,298,667 | −170 | 87 | 12 |
| 58,298,695 | −172 | 83 | 12 |
| 58,298,721 | −173 | 82 | 12 |
| 58,298,827 | −174 | 73 | 12 |
| 58,299,369 | −179 | 50 | 12 |
| 58,299,401 | −181 | 40 | 13 |
| 58,336,474 | −169 | 89 | 13 |
| 58,336,475 | −170 | 89 | 12 |
| 58,336,715 | −174 | 77 | 12 |
| 58,337,301 | −169 | 90 | 13 |
| 58,337,309 | −171 | 88 | 13 |
| 58,337,323 | −172 | 87 | 13 |
| 58,337,337 | −173 | 84 | 13 |
| 58,338,087 | −182 | 37 | 14 |
| 62,909,445 | −175 | 56 | 14 |
| 62,909,459 | −176 | 55 | 14 |
| 62,909,481 | −177 | 54 | 14 |
| 62,909,487 | −178 | 53 | 14 |
| 62,909,493 | −179 | 52 | 14 |
| 62,909,507 | −180 | 51 | 14 |
| 62,909,589 | −181 | 44 | 14 |
| 62,909,603 | −182 | 41 | 14 |
| 64,434,672 | −174 | 78 | 14 |
| 64,434,673 | −175 | 78 | 13 |
| 64,434,866 | −181 | 45 | 13 |
| 64,434,867 | −182 | 45 | 12 |
| 64,434,948 | −180 | 52 | 11 |
| 64,434,949 | −181 | 52 | 11 |
| 64,434,987 | −182 | 51 | 11 |
| 64,482,747 | −176 | 57 | 11 |
| 64,482,753 | −177 | 56 | 11 |
| 64,482,759 | −178 | 55 | 11 |
| 64,482,765 | −179 | 54 | 12 |
| 64,482,779 | −180 | 53 | 13 |
| 64,483,273 | −183 | 42 | 14 |
| 64,517,499 | −176 | 71 | 14 |
| 64,517,815 | −184 | 35 | 15 |
| 64,560,801 | −177 | 58 | 15 |
| 64,560,819 | −178 | 57 | 15 |
| 64,560,868 | −182 | 52 | 14 |
| 64,560,869 | −183 | 52 | 13 |
| 64,560,890 | −179 | 55 | 13 |
| 64,560,891 | −180 | 55 | 12 |
| 64,560,901 | −181 | 54 | 13 |
| 64,560,954 | −181 | 55 | 12 |
| 64,560,955 | −182 | 55 | 12 |
| 64,561,021 | −179 | 56 | 13 |
| 64,561,024 | −180 | 56 | 13 |
| 64,561,025 | −181 | 56 | 13 |
| 64,561,038 | −183 | 53 | 13 |
| 64,561,039 | −184 | 53 | 12 |
| 64,561,057 | −183 | 54 | 13 |
| 71,175,133 | −185 | 38 | 14 |
| 71,175,845 | −185 | 44 | 14 |
| 71,175,887 | −186 | 39 | 15 |
| 71,220,640 | −170 | 90 | 14 |
| 71,220,641 | −171 | 90 | 13 |
| 71,221,370 | −177 | 59 | 13 |
| 71,221,371 | −178 | 59 | 12 |
| 71,221,393 | −179 | 58 | 13 |
| 71,221,403 | −180 | 57 | 14 |
| 71,221,406 | −181 | 57 | 13 |
| 71,221,407 | −182 | 57 | 12 |
| 71,221,601 | −185 | 46 | 12 |
| 71,246,890 | −169 | 91 | 13 |
| 71,246,891 | −170 | 91 | 13 |
| 71,246,899 | −172 | 89 | 13 |
| 71,246,923 | −174 | 83 | 14 |
| 71,247,031 | −176 | 75 | 14 |
| 71,247,089 | −177 | 72 | 15 |
| 71,247,272 | −178 | 60 | 15 |
| 71,247,273 | −179 | 60 | 14 |
| 71,247,279 | −180 | 59 | 15 |
| 71,247,293 | −181 | 58 | 16 |
| 71,247,305 | −183 | 56 | 16 |
| 71,247,311 | −184 | 55 | 16 |
| 71,247,317 | −185 | 54 | 16 |
| 71,247,391 | −186 | 45 | 16 |
| 71,247,421 | −187 | 40 | 17 |
| 71,252,643 | −188 | 33 | 18 |
| 71,252,675 | −188 | 35 | 18 |
| 71,331,190 | −171 | 91 | 17 |
| 71,331,191 | −172 | 91 | 16 |
| 71,331,209 | −169 | 92 | 17 |
| 71,331,212 | −170 | 92 | 17 |
| 71,331,213 | −171 | 92 | 17 |
| 71,331,221 | −173 | 90 | 17 |
| 71,331,338 | −175 | 79 | 17 |
| 71,331,339 | −176 | 79 | 16 |
| 71,331,442 | −177 | 73 | 16 |
| 71,331,443 | −178 | 73 | 16 |
| 71,332,080 | −186 | 46 | 16 |
| 71,332,081 | −187 | 46 | 15 |
| 71,370,889 | −175 | 80 | 16 |
| 71,370,960 | −174 | 84 | 16 |
| 71,370,961 | −175 | 84 | 15 |
| 71,371,004 | −176 | 80 | 15 |
| 71,371,005 | −177 | 80 | 15 |
| 71,371,109 | −179 | 70 | 15 |
| 71,372,497 | −189 | 30 | 16 |
| 71,430,183 | −180 | 61 | 16 |
| 71,430,280 | −184 | 56 | 15 |
| 71,430,281 | −185 | 56 | 14 |
| 71,430,294 | −183 | 57 | 14 |
| 71,430,295 | −184 | 57 | 14 |
| 71,430,307 | −186 | 55 | 15 |
| 71,430,406 | −185 | 57 | 14 |
| 71,430,407 | −186 | 57 | 13 |
| 71,430,485 | −181 | 60 | 13 |
| 71,430,495 | −182 | 59 | 14 |
| 71,430,547 | −180 | 65 | 14 |
| 71,430,610 | −181 | 61 | 14 |
| 71,430,611 | −182 | 61 | 13 |
| 71,430,653 | −183 | 60 | 14 |
| 71,430,660 | −184 | 58 | 15 |
| 71,430,661 | −185 | 58 | 15 |
| 71,430,975 | −188 | 41 | 15 |
| 71,431,247 | −188 | 45 | 15 |
| 71,479,978 | −179 | 71 | 15 |
| 71,479,979 | −180 | 71 | 14 |

</details>

## West exit and layout

The first landing outside the old frame occurs at **(−185, 38) facing west at 71,175,133**. The following departure needs another tile column. The [prefix conditions](GainSeventyTwo/Threshold.lean) force at least seven tiles left, six right, seven below and six above the original grid at the checkpoint, with at least three bits per cell.

The endpoint has [102,015 nonzero cells](GainSeventyTwo/Population.lean) with exact bounds x = −189…199 and y = −196…186. A 400 × 384 tiled snapshot admits 24 origins. To put all 37 probes in one tile now requires a 400 × 400 snapshot. Of the [63 aligned origins](GainSeventyTwo/Layout.lean), 56 also contain the predicted approach rectangle. This placement calculation gives no guarantee about future motion.

## Reproduction

Run from this directory with Python 3.10 or later and a C++17 compiler. A cold build includes the previous checkpoints.

```sh
python3 -B verify_gain_seventy_two.py --forecast
```

The [audit](verify_gain_seventy_two.py) regenerates 619 sources, builds the Lean target, checks declaration axioms and compares the table to a single-cell simulation. The [new chain](GainSeventyTwo/Chain.lean) covers 4,200 intervals in 616 blocks and 105 stages. Add `--atlas /path/to/highways.csv` for the pinned Atlas row or `--fresh` to replay the entire dependency closure in the kernel.

The independent C++ simulation checks nine complete endpoint tapes and poses against Lean snapshots. Golly 5.0 resumed from the previous checkpoint and agreed with Swift replay from blank at all eight new clocks. To compare Golly endpoints too, pass `--golly DIR` with `DIR/run-<steps>/state.json` for 67,108,864 and the clocks below. Endpoint comparisons alone cannot determine visit counts.

| Steps | x | y | Facing | Nonzero cells |
|---:|---:|---:|---|---:|
| 71,175,133 | −185 | 38 | West | 98,531 |
| 71,220,625 | −169 | 90 | West | 98,666 |
| 71,220,626 | −169 | 89 | South | 98,666 |
| 71,252,643 | −188 | 33 | West | 99,474 |
| 71,331,190 | −171 | 91 | North | 100,044 |
| 71,331,222 | −173 | 89 | South | 100,050 |
| 71,479,979 | −180 | 71 | West | 102,166 |
| 75,497,472 | 2 | −18 | South | 102,015 |

The final canonical Golly state has SHA-256 digest `9b83c87c49c7907c3f5c20a59678feca871c2a0d4962ea5eaf8627cc876ba02e`.

## Next numerical test

The optional forecast predicts an east exit at (200, 85) at 78,026,023. It compares the complete proposed tapes at 80,668,928 and 80,669,075 and checks the guarded approach at **80,669,013**. The predicted 194 further probe departures comprise 176 at the fixed sites, meeting their lower bound exactly, and three at each right-turn probe. Only six separate the forecast from the aggregate bound. These predictions are outside the Lean proof.

Golly 5.0 continued separately from the verified endpoint. The complete tapes and poses agreed with Swift and C++ replay from blank at these four additional clocks.

| Forecast steps | x | y | Facing | Nonzero cells |
|---:|---:|---:|---|---:|
| 78,026,023 | 200 | 85 | East | 102,376 |
| 80,668,928 | −168 | 98 | South | 103,287 |
| 80,669,013 | −169 | 100 | West | 103,288 |
| 80,669,075 | −170 | 95 | West | 103,298 |

The shortest route to a formal result would continue 5,171,456 moves from the saved endpoint and check the earlier [full tape proposal](GainOnly/Tape.lean). A guarded comparison 85 moves later needs just the pose and 37 phases. The [entry point](GainSeventyTwo.lean) relates both routes to the existing highway certificate.
