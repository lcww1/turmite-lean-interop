# A two-visit corner has an exact lifetime

[Lean entry point](Switch16.lean) · [General theorem](../../docs/ExtremeVisits.md) · [Earlier switch result](SWITCH-GUARD.md) · [Verification](verify_switch16.py) · [Offline reader](extreme_visits.py)

For the primitive rule `LLLRLLRRLLLLRRR` the first **16,777,216** moves from blank have a complete Lean proof. A separate continuation proves exactly how the one exceptional corner disappears. The later highway switch is **still conditional**.

## A complete list from one snapshot

Start facing north. At 16,777,216 moves the head is at (−140, 120) facing south. A southeast extreme has no other reached site at least as far east and at least as far south. Reflect the inequalities for the other three directions. Include both the starting point and the current head. Count departures before the checkpoint.

| Direction | Extremes | With three departures | With two |
| --- | ---: | ---: | ---: |
| Northeast | 5 | 5 | 0 |
| Northwest | 6 | 6 | 0 |
| Southeast | 8 | 7 | 1 |
| Southwest | 3 | 3 | 0 |

[All 22 sites](Switch16/Frontiers.lean) are distinct, by [Advance.totals](Switch16/Checkpoint.lean). The statement `Switch16.each` is an equivalence in both the coordinate and the count. The proof checks the four lists against the decoded endpoint and invokes [Marks.history](../../TurmiteInterop/CornerCertificate.lean). The word starts with three left turns. The theorem `Switch16.sharp` bounds the count at any extreme at any time by three and exhibits equality in every direction at move 12. For each of the 21 sites at the bound, `Switch16.saturated` proves that a further departure there will rule out extremality in the same direction forever.

An independent simulation counts 610,443 distinct departure cells but only 602,930 nonzero cells. It finds the very same frontier whether using the complete history or the surviving symbols with both endpoints. Those two population totals are numerical checks.

## The exception

Let *z* = (376, 341). The theorem [Switch16.lifetime](Switch16.lean) holds for **all** times *t*.

> *z* is a southeast extreme through *t* if and only if 16,329,027 ≤ *t* < 17,276,019.

Two explicit arrivals four moves apart and a count of two exhaust its pre-checkpoint history. A further [498,803 moves](Switch16/Coda.lean) exclude departures in *x* ≥ 376, *y* ≤ 341, including departures at *z*. The final landing at (376, 331) is the first new competitor, so the old extreme is lost permanently after 946,992 instants. The proof goes a further 217 steps to identify the next two arrivals. No claim about the total number of visits over the infinite future is needed.

| Arrival at *z* | Earlier departures | Turn |
| ---: | ---: | --- |
| 16,329,027 | 0 | L |
| 16,329,031 | 1 | L |
| 17,276,103 | 2 | L |
| 17,276,235 | 3 | R |

The loss occurs **84 moves before** the third arrival. It precedes the change of turn by 216 moves.

## Loss order for all 22 sites

The [ordered table](Sweep22.lean) gives the first loss of **each** extreme identified at 16,777,216. A loss time is a landing clock. At the preceding clock the site is still extreme. A site can lose its place only once in a fixed direction because the competing point remains in the reached set.

| Original direction | Number | First loss | Last loss |
| --- | ---: | ---: | ---: |
| Northeast | 5 | 17,257,259 | 17,260,311 |
| Northwest | 6 | 17,260,996 | 17,264,044 |
| Southwest | 3 | 17,265,353 | 17,267,417 |
| Southeast | 8 | 17,271,818 | 17,276,158 |

For 21 sites, the ant returns while the site is still extreme, reads 3 and turns right. The departure ends its extremality on the very next landing. The one site with count two loses its place a move after (375, 332) and 87 moves before (377, 342). This is an observation proved for this list. The general count theorem does not require a site at its bound to stay extreme until the ant returns.

* `Sweep.complete` identifies the rows with the original census. `Sweep.order` checks distinct sites, strict chronological order and the exceptional record. `Sweep.correct` gives each exact survival interval after the checkpoint. It also excludes earlier returns during that interval and characterises whether the departure immediately before the loss came from the site itself.
* `Sweep.sharp` states that for any time from the checkpoint onward, all 22 have lost their places in their original directions if and only if the time is at least **17,276,158**. The last site is (379, 348). This concerns the old list. New sites may have become extreme.
* The [individual tests](Sweep22/Test.lean) use [existing checkpoints](Sweep22/Chain.lean) to reach the last instant of extremality. Each test covers the visible marks by three bounds, the site itself and two auxiliary points lying strictly behind it on one axis each. The [soundness proof](Sweep22/Sound.lean) uses the same coverage check as the library certificate. The auxiliary points need never have been reached. The library’s interval theorem fills in all intermediate times, and its count theorem excludes survival after the departure. No additional long replay is needed.

## A counterexample in the first 26 moves

The pattern for the 21 sites does **not** hold for all maximum-count sites of this very rule. Already at moves 15, 19 and 23 the ant visits (0, 1). At move 24 the site has had three departures. It remains a northwest extreme through move 25. The next landing, (−1, 1), removes it from the list. The ant has come from (−1, 0).

[`Sweep.earlier`](Sweep22.lean) specialises a [26-move example](Sweep22/Opening.lean) that needs only the first seven cyclic turns LLLRLLR. The [library theorem](../../docs/TurnPrefix.md) proves these seven letters are necessary and sufficient for the entire 26-move path. Other paths might also exhibit a loss from a distance.

## Two passages through a square

Use moves 16,329,024 and 62,357,126 as the two offset-zero anchors. In each case the head faces south at the top right of a unit square. Translate the earlier square by (167, −39). The lower pair (375, 341) and (376, 341) then becomes (542, 302) and (543, 302).

The [30-pair comparison](Switch16/Twins.lean) is conditional on `Middle` for the second passage. Its first passage is proved from blank. The whole tapes need not agree. Each contiguous interval below is maximal **around offset zero in this alignment**.

| Compared data | Inclusive offsets | Length | First unequal offsets on each side |
| --- | --- | ---: | --- |
| Translated positions | −8 … +19 | 28 | −9, +20 |
| Positions, incoming headings and pre-write symbols | −3 … +10 | 14 | −4, +11 |

At offset +11 the readings are 4 and 5. Both cause a left turn. At +19 they are 5 and 6, which prescribe opposite turns. The next positions separate. Neither finite match proves an infinite highway. The numerical recurrence count, including overlapping occurrences, shows why uniqueness would also be unwarranted.

| Through move, inclusive | Same 27 displacements | Same 14 heading and symbol pairs | Both at the stated relative offset |
| ---: | ---: | ---: | ---: |
| 16,777,216 | 5 | 9 | 3 |
| 62,357,192 | 19 | 32 | 16 |

## What remains conditional

The southeast order above concerns the visited set. The northeast and southwest corners below belong to the **moving rectangle** in Tim McNamara’s translated-cycler test.

* The proposed cut is at 61,587,456. After the 16,777,216 checkpoint there are 44,810,240 moves to that cut, or 2,735 full blocks of 16,384 moves. The verified continuation to the loss of (376, 341) reduces this to **44,311,437**. [Switch16.shorter](Switch16.lean) proves that `Middle` is equivalent to `Clean rest ∧ Input rest` for the state reached from this checkpoint. The first term imposes zeros throughout *x* ≥ 543, *y* ≤ 302. The second checks the pose and specified part of the tape. Since both endpoints lie outside that sector, [clean_iff](SwitchGuard/Sector.lean) turns those zeros into a proof of no earlier departures there.
* The old `by_frame` requires a full narrow replay from blank. `Switch16.join_tail` and `Switch16.histories` start at `Coda.at17276019`. They require only the 44,311,437-move narrow segment plus a successful pose and 1,059-tile comparison at the cut. The alternative `Switch16.candidate` requires the same segment to end at the supplied snapshot. None of these segments to the cut is proved. From the specified cut the existing replay covers another 769,736 moves to the proposed entrance *T* = 62,357,192.
* Under `Middle`, `Switch16.east` proves the eastern site (543, 302) is visited only at *T* − 63 and *T* − 59. For (542, 302), the full two-visit history at *T* − 64 and *T* − 60 is equivalent to **any one** of 848 absence tests. Pick a single integer *y* from −545 through 302 and show that (542, *y*) was never reached through the cut. [Switch16.west_iff](Switch16.lean) supplies the [column lemma](Switch16/Column.lean) with the verified approach and exactly the readiness condition derived from `Middle`. It does not infer absence from a single zero.
* Under the entrance hypothesis the [previous schedule](Opposite/SwitchSchedule.lean) puts the northeast interruption at lag 124 and the southwest ones at lags 496 and 620. Under the narrow replay and comparison, the two permanent marks witness the first interruption. The western mark witnesses offsets 8 through 37, the eastern one offsets 38 through 121.

## Reproduce

Run from `studies/atlas-cohort` using the pinned Lean toolchain. The simulation in the optional numerical mode supplies no premise to Lean. The offline reader takes its data from the certified Lean lists. For navigation to the other studies, generate the [complete viewer](../../docs/Verification.md) instead.

```sh
LEAN_NUM_THREADS=2 python3 -B verify_switch16.py --numerical
python3 -B extreme_visits.py --output /new/path/extreme-visits.html
python3 -B benchmark_switch16.py
```

The verifier regenerates 561 modules and checks 543 blocks. The benchmark times the sixteen original 1,024-move reductions in the block ending at 10,223,616. It then compares three subdivisions of the slowest on identical inputs. The verifier accepts `--fresh` for a further replay of the full import closure. See the [audit](REVIEW-SWITCH16.md) for the narrower replay actually run.
