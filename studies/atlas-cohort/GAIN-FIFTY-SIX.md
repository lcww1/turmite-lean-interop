# LLRRLLR through 58,720,256 moves

[Lean entry point](GainFiftySix.lean) · [Record table](#the-86-records) · [Previous checkpoint](GAIN-FORTY-EIGHT.md) · [Reproduction](#reproduction)

Starting from blank, the ant reaches **(44, 42) facing north**. It has now departed once from the northwest region used by the proposed highway test. The location and time matter because the first such departure both changes a required digit and leaves the original test viable.

## The first sample departure

Take x ≤ −169 and y ≥ 90. The [sample theorem](GainFiftySix/Sample.lean) and the [replay](GainFiftySix.lean) give the following exact history through this checkpoint.

| Time | Head | Facing | Phase at (−169, 90) |
|---:|---|---|---:|
| 58,337,301 | (−169, 90) | West | 0 |
| 58,337,302 | (−169, 89) | South | 1 |
| 58,720,256 | (44, 42) | North | 1 |

No other departure in the region occurs. At any prefix length *n*, the number of departures from each site in the region is zero except at (−169, 90) when *n* > 58,337,301, where it is one. The corresponding tape phases follow from [Itinerary.ink_rank](../../TurmiteInterop/Itinerary.lean). This implication needs the count. An observed phase of one by itself would also permit eight departures.

The [earlier approach test](GainTwentyFour/Sample.lean) allows the ant to use 31 particular sites in that infinite region. This is one of them. The other 30 are still blank. Six more sites at x = −168 may have any right-turn phase at the target. At this checkpoint they are all zero.

The proposed test at 80,669,013 is **21,948,757 moves away**. The [continuation theorem](GainFiftySix/Continuation.lean) translates the 37 phase conditions into congruences on future departure counts. In particular, (−169, 90) needs phase six, hence five more departures modulo seven. Summing the least nonnegative requirements gives 79 departures on the 31 sites and at least 12 on the six right-turn sites. Every accepting continuation therefore needs **at least 91 departures on those 37 sites**. Geometry may require more. The guard, pose and future phase conditions still have to be checked before the highway follows from blank.

## The 86 records

For each prefix of *n* moves, ask whether any departure has x ≤ *a* and y ≥ *b*, with *a* ≤ −169. A timed record answers yes when its coordinates meet the two bounds and its time is strictly less than *n*. The [record proof](GainForty/Records.lean) forces every exact list of timed witnesses to include each of the 86 records. This lower bound concerns lists answering all prefixes by this rule.

For any one prefix, discard later entries and then remove sites dominated by others. The [fixed-prefix theorem](GainFortyEight/Fixed.lean) and [profile calculation](GainFiftySix/Profile.lean) give an exact minimum for each prefix. **Fourteen sites suffice**, and all fourteen are necessary precisely for 58,338,088 ≤ *n* ≤ 58,720,256. In that interval, the greatest height reached at or west of each x cutoff is as follows.

| x | −182 | −181 | −180 | −179 | −178 | −177 | −176 | −175 | −174 | −173 | −172 | −171 | −170 | −169 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| y | 37 | 40 | 43 | 50 | 51 | 52 | 53 | 54 | 77 | 84 | 87 | 88 | 89 | 90 |

<details>
<summary>All 86 records, with the minimum size for the prefix just after each departure</summary>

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

</details>

## How the replay works

The [scan](GainFortyEight/Scan.lean) starts at the previous 50,331,648-move endpoint and carries forward its 55 records. The [generator](generate_gain_fifty_six.py) proposes 31 new record times and a one-move stage for the sample departure. Lean checks 4,129 intervals in 545 blocks and combines them into [34 stages](GainFiftySix/Stages.lean). The [chain](GainFiftySix/Chain.lean) checks that each western departure has an available record no later than the start of its stage.

A record identifies a first occurrence. It cannot exclude later visits to the same point. For this reason the stage guard also forbids the entire northwest region after the sample move. The resulting guard is time sensitive. To pass the sample departure its cutoff must equal 58,337,301. Eight moves later the record at (−171, 88) already requires a greater cutoff. [Lean proves](GainFiftySix/Threshold.lean) the sharp limit for a single frozen cutoff is 58,337,309 moves, even with enough space. The original sample guard remains valid for the entire prefix.

The first landing outside the old frame is at **(34, 176) facing north at 53,490,032**. The next move requires a new row of tiles. On the original tile grid, the exact final replay requirements are six additional tiles on each side and at least three bits per cell. The [endpoint](GainFiftySix/Population.lean) has 95,277 nonzero cells with [tight bounds](GainFiftySix/Layout.lean) x = −182…191 and y = −189…182. A minimal tiled snapshot is 384 × 384. Of 143 possible origins, 16 put all 37 probes in one tile. Twelve of these also permit extension to the proposed 400 × 400 frame containing the forecast rectangle. That last statement concerns placement only.

## Reproduction

From this directory, run the full audit with Python 3.10 or later and a C++17 compiler. The Lean build includes the earlier prefix and can take substantial time on a cold cache.

```sh
python3 -B verify_gain_fifty_six.py --forecast
```

The [audit](verify_gain_fifty_six.py) regenerates 548 sources, builds the Lean target, checks the declaration axioms, and compares an independent single-cell simulation with every printed record and prefix size in the table. C++ replay from blank supplies eight complete tape and pose comparisons against the Lean snapshots. The audit also checks rejection of a guard cutoff just before or just after the sample time. Add `--fresh` for a separate kernel replay of the full dependency closure. Add `--atlas /path/to/highways.csv` to check the pinned Atlas row.

Golly 5.0 continued from the previous checkpoint. Swift replayed from blank. They agreed at all seven new clocks below. These are endpoint checks. The no-revisit claim follows from the guarded Lean proof.

| Steps | x | y | Facing | Nonzero cells |
|---:|---:|---:|---|---:|
| 53,490,032 | 34 | 176 | North | 91,272 |
| 53,498,645 | −169 | 86 | West | 91,351 |
| 56,623,104 | 24 | 14 | South | 92,587 |
| 58,337,301 | −169 | 90 | West | 95,110 |
| 58,337,302 | −169 | 89 | South | 95,111 |
| 58,338,087 | −182 | 37 | West | 95,105 |
| 58,720,256 | 44 | 42 | North | 95,277 |

To compare saved Golly states, pass `--golly DIR` with `DIR/run-<steps>/state.json` for the seven clocks above and 50,331,648. The SHA-256 digest of the canonical final Golly state is `191147ec9d091d523949c1b26aa14baebbda1e0af0c559a02f3a5ba3c173bb2d`.

## Next numerical test

The optional forecast extends the single-cell simulation to **67,108,864**. It predicts a first exit to the south at (43, −193) at 64,579,486, 124 timed records, and no further northwest sample departures. The single-prefix optimum is predicted to reach 15 before falling to 13 at the endpoint. These predictions remain outside the Lean proof.
