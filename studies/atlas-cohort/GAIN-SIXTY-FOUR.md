# LLRRLLR through 67,108,864 moves

[Lean entry point](GainSixtyFour.lean) · [Visit-count theorem](GainSixtyFour/Axis.lean) · [Record table](#the-124-records) · [Previous checkpoint](GAIN-FIFTY-SIX.md)

The blank orbit reaches **(34, −50) facing south** at 67,108,864. No departure touches any of the 37 approach probes during these additional 8,388,608 moves. The proposed test at 80,669,013 is still 13,560,149 moves away. A geometric constraint on visits raises the necessary number of remaining departures at its probes **from 91 to 133**.

## Why 42 more departures are necessary

A successful test prescribes 31 individual phases and allows three possible right-turn phases at each of six further sites. The [earlier phase argument](GainFiftySix/Continuation.lean) requires 79 departures on the first group and at least 12 on the second. The [preservation proof](GainSixtyFour/Preservation.lean) keeps all these requirements in force. The only nonzero probe remains (−169, 90) at phase one. Its target phase six requires five more departures modulo seven.

There is also a constraint independent of the tape. At an interior visit an ant that turns left or right uses exactly one horizontal and one vertical edge. For a centre and its two horizontal neighbours away from the path endpoints, the **centre count cannot exceed the sum of those neighbour counts**. Each visit to the centre uses a horizontal edge incident to one of the neighbours. A single occurrence of a neighbour cannot supply two such edges because the ant always turns. The same inequality holds vertically. [Lean proves both cases](GainSixtyFour/Axis.lean) for any rule, initial state and duration, including boundary terms when a path endpoint lies on the triple.

Apply that inequality to six centres. The entries below are the least additional departure counts compatible with the phase requirements. In every row the two neighbour residues sum to less than the centre needs. At least one neighbour must therefore make a whole additional cycle of seven departures.

| Centre | Axis | Centre needs | First neighbour | Second neighbour | Minimum combined |
|---|---|---:|---|---|---:|
| (−174, 90) | Horizontal | 4 | (−175, 90) × 1 | (−173, 90) × 0 | 8 |
| (−174, 91) | Horizontal | 4 | (−175, 91) × 1 | (−173, 91) × 0 | 8 |
| (−171, 91) | Horizontal | 5 | (−172, 91) × 3 | (−170, 91) × 1 | 11 |
| (−173, 92) | Horizontal | 6 | (−174, 92) × 2 | (−172, 92) × 0 | 9 |
| (−171, 93) | Vertical | 5 | (−171, 92) × 1 | (−171, 94) × 2 | 10 |
| (−169, 93) | Vertical | 3 | (−169, 92) × 1 | (−169, 94) forbidden | 8 |

The last row uses the approach guard to exclude (−169, 94). Its lower neighbour must itself receive at least eight more departures. The [six neighbour groups](GainSixtyFour/Wraps.lean) are disjoint and require at least 54 departures in total. The other 20 fixed probes require another 67. Adding the six right-turn probes gives **54 + 67 + 12 = 133**. This lower bound is conditional on passing the guarded approach test. Whether the blank orbit reaches that test remains open.

## The 124 records

A query specifies a prefix of *n* moves and asks whether any departure lies at x ≤ *a* and y ≥ *b*, where *a* ≤ −169. It suffices to search the records below with time strictly less than *n*. The [exact history proof](GainSixtyFour.lean) forces all 124 entries in any list of timed witnesses answering these queries for every prefix. The previous checkpoint supplied 86 of them.

At any **one** prefix, delete the later entries and remove sites dominated by other retained sites. The [resulting minimum](GainSixtyFour/Profile.lean) reaches 15 exactly for prefix lengths **64,517,816 through 64,560,868 inclusive**. This lasts 43,053 moves. After the last record, at 64,561,057, the minimum is 13. The final best heights by x cutoff explain why the 16 western columns yield only 13 distinct levels.

| x | −184 | −183 | −182 | −181 | −180 | −179 | −178 | −177 | −176 | −175 | −174 | −173 | −172 | −171 | −170 | −169 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| y | 53 | 54 | 55 | 56 | 56 | 56 | 57 | 58 | 71 | 78 | 78 | 84 | 87 | 88 | 89 | 90 |

<details>
<summary>All 124 timed records with the minimum size immediately after each departure</summary>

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

</details>

## The south exit and tape layout

The first landing outside the old frame is at **(43, −193) facing south at 64,579,486**. Only the following move requires the extra row below. Relative to the original grid, the final replay needs at least six tiles to the left, six to the right, seven below and six above, with three bits per cell. The [threshold proof](GainSixtyFour/Threshold.lean) gives the exact conditions at each earlier prefix too.

The [endpoint tape](GainSixtyFour/Population.lean) has 98,441 nonzero cells, with tight bounds x = −184…194 and y = −193…184. The [layout theorem](GainSixtyFour/Layout.lean) gives 42 possible origins for a 384 × 384 tiled snapshot. None of them can read all 37 probes from a single tile. A 400 × 384 snapshot is minimal for that purpose and has 18 aligned origins. Sixteen can add one row of tiles above to cover the proposed 400 × 400 approach rectangle. This last calculation concerns placement only.

## Reproduction

From this directory, run the audit with Python 3.10 or later and a C++17 compiler. A cold build includes all preceding checkpoints.

```sh
python3 -B verify_gain_sixty_four.py --forecast
```

The [audit](verify_gain_sixty_four.py) regenerates 554 sources, builds the Lean target, checks declaration axioms and compares the printed table to an independent single-cell simulation. The [chain](GainSixtyFour/Chain.lean) checks 4,135 intervals in 551 blocks and 40 stages. Add `--atlas /path/to/highways.csv` to check the pinned Atlas row or `--fresh` to replay the full dependency closure in the kernel.

The C++ replay checks eight complete endpoint tapes and poses against Lean snapshots. Golly 5.0 continued from the previous endpoint and agreed with Swift replay from blank at all seven new clocks. For the optional Golly comparison, pass `--golly DIR` with `DIR/run-<steps>/state.json` for 58,720,256 and each of the seven clocks below. The no-visit statement follows from the guarded replay across the intervals.

| Steps | x | y | Facing | Nonzero cells |
|---:|---:|---:|---|---:|
| 62,909,445 | −175 | 56 | West | 96,221 |
| 64,517,815 | −184 | 35 | West | 97,408 |
| 64,560,819 | −178 | 57 | West | 98,069 |
| 64,560,868 | −182 | 52 | North | 98,069 |
| 64,561,057 | −183 | 54 | West | 98,092 |
| 64,579,486 | 43 | −193 | South | 98,326 |
| 67,108,864 | 34 | −50 | South | 98,441 |

The SHA-256 digest of the canonical final Golly state is `b42e348a12a3eaf3cbeb69fbb67ab3d26c4135338f4f6f30a46b91ce63947df4`.

## Next numerical test

The optional forecast to **75,497,472** predicts a first west exit at (−185, 38) at 71,175,133. The ant returns to (−169, 90) at 71,220,625 without creating a new record. The simulation counts 36 additional sample departures, bringing the blank-orbit total to 37 on 12 sites. Both (−169, 90) and (−170, 90) have seven departures and phase zero at the forecast endpoint. The predicted log has 192 entries, with a peak single-prefix size of 18 and a final size of 14.

A next proof should count visits to these sites through the intervals. The two zero phases cannot distinguish seven departures from none, and a dominance record alone cannot detect a return. These forecasts are outside the Lean proof.
