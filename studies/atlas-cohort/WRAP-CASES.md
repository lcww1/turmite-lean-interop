# Two edges can change at the period boundary

[Lean results](WrapCases.lean) · [Blank replay records](wrap-cases-verified.csv) · [Selection](next-30.csv) · [Prior 100 cases](SHORT38.md)

Slide a tight rectangle over *p* consecutive departures, beginning at the observation onset *T*. Count the runs of equal rectangles at offsets 0 through *p − 1*. The slide from *p − 1* to *p* wraps to a translated copy of the first rectangle. It contributes no new run to this count.

**Two blank-board examples lose an edge and gain a different edge on that same final slide.** No slide among the earlier *p − 1* slides loses and gains simultaneously. The [edge-count identity](Short38/Edges.lean) therefore accounts for both missing runs. One is the omitted slide and the other comes from changing two edges in that slide. In the earlier 100 proofs no simultaneous change occurred at the wrap.

| Rule | Least period and drift | Position | Pose | Observation | First rectangle | Runs / bound |
|---|---|---:|---:|---:|---:|---:|
| [LLRRLLLRLRR](WrapCases/First.lean) | 62, (−1, 1) | 547,470 | 547,471 | 547,533 | 547,533 | 3 / 5 |
| [LRRRRLRRRLLRRR](WrapCases/Second.lean) | 240, (−2, 2) | 3,440,816 | 3,440,817 | 3,440,817 | 3,440,876 | 7 / 9 |

Both rules are primitive and flexible. For every start *s*, some period and drift pass Tim McNamara’s translated-cycler rectangle test exactly when *s* reaches the first rectangle clock. Thus the same boundary geometry occurs with zero delay and with 59 consecutive failed starts.

## Reading the change at the entrance

The [two-cell criterion](WrapCases/Boundary.lean) holds for every walk with translating full observations from *T ≥ 1* and positive lag *p*. Take the two tight boxes at *T − 1* and *T*. Test the departure at *T − 1* against the second box and the departure at *T − 1 + p* against the first. If both fit, the wrap leaves the box unchanged. If both miss, the wrap is paired. Both implications are equivalences. The preceding position translates even when the preceding observation differs. Import `WrapCases.Boundary` for `slide_equal` and `wrap_test` without importing any long trajectory.

[Crossing.boundary](WrapCases/Crossing.lean) moves the test back one period to the rectangles beginning at *T − 1* and *T*. The predecessor position translates even though its reading fails to match. The test applies to any tight hulls. In all three cases the incoming point lies outside the prior hull. A loss means the outgoing point also lies outside the new hull. The coordinates below come from the independent [unit-step replay](verify_wrap.py), with east and north edges inclusive.

| Rule | Outgoing | Incoming | East edge | North edge |
|---|---|---|---|---|
| LLRRLLLRLRR | (−30, 44) | (−31, 45) | −30 to −31 | 44 to 45 |
| LRRRRLRRRLLRRR | (−46, 106) | (−48, 108) | −46 to −47 | 107 to 108 |
| LLRRLLR | (−169, 95) | (−171, 97) | −169 throughout | 96 to 97 |

### A gain without a loss, conditional on the entry

[LLRRLLR](WrapCases/Third.lean) has a different geometry. Given [Arrival T](WrapCases/Gain.lean), the first hull contains the predecessor, yet the boundary changes. There are eight runs against a bound of nine, no paired slides, least period 204 and drift (−2, 2). Its observation onset is exactly *T* and its first successful rectangle is at *T + 48*, again allowing any positive lag.

The hypothesis requires a west-facing head at (−170, 95) and agreement with the [packed entry](WrapCases/GainData.lean) on the entire forward sweep of the 11 by 10 panel rooted at (−179, 90). This includes 37 nonzero cells and zeros everywhere else in that sweep, including beyond the panel. No condition is imposed on the field outside the sweep. The numerical replay gives *T = 80,669,075*, hence *T + 48 = 80,669,123*. Establishing this entry from blank in Lean remains open here. The [two-row census](WrapCases.lean) excludes this case.

## Reuse and verification

Import `WrapCases` from this study. Each joint case provides `verified` of type `Short62.Proved claim`, `result` of type `Short62.Record`, `rectangle` and `wrap` under `AtlasFrontier.WrapCases.<rule>`. The conditional results live under `AtlasFrontier.LastFailure.LLRRLLR`. The [generic crossing theorem](WrapCases/Crossing.lean) accepts a certified period path, translation, tight panel plan and endpoint checks. It proves facts about every valid choice of windows.

The two [blank prefixes](WrapLong) use the library’s moving-window checker in segments of at most 1,024 moves, grouped into 245 independently buildable blocks. The [dense bridge](WrapCases/Dense.lean) checks every phase and the head at moves 547,469 and 3,440,815. It transports the whole history bound into the dense replay used by the existing short-case verifier. The remaining 126 and 242 moves bring the total to 3,988,652.

From this directory, run the smaller proof first or audit both plus the conditional case.

```sh
python3 -B verify_wrap_cases.py --first
python3 -B verify_wrap_cases.py
lake env lean --run WrapCasesExport.lean
```

To repeat the module-by-module kernel checks used here, run the following after the full build.

```sh
lake env leanchecker --verbose WrapLong.LLRRLLLRLRR
lake env leanchecker --verbose WrapLong.LRRRRLRRRLLRRR
lake env leanchecker --verbose WrapCases
```

The [audit](verify_wrap_cases.py) regenerates the proposed certificates, builds the proofs, checks their axiom lists, compares the two-row export and independently replays the geometry. Use `--fresh` to replay the entire import closure in a fresh kernel environment, `--atlas PATH` for the pinned Atlas CSV and `--decider CHECKOUT` for the archived decider in both orientations. The full audit numerically traverses the long orbit even though that entrance is conditional in Lean. The archived decider agreed at 4, 63 and 6 selected starts respectively, giving 146 comparisons across both orientations.

These three cases came from the [wider screen](REVIEW50331648.md). The [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) records the words, dynamical clocks and prior credits. The rectangle criterion is [Tim McNamara’s](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). Our contribution here is the formal boundary analysis and its application to these previously reported trajectories.
