# Verification record for the shared rectangle and lag 3,048

29 December 2026 · [Onsets](PAIR259.md) · [All intervals](PAIR-ALL.md) · [General lemma](CORNER.md) · [Frontier](FRONTIER3048.md) · [Control](MEGA4.md) · [Benchmark](INCREMENTAL.md)

## Blank walks

Lean 4.37.1 checked [both walks](Pair259.lean), the [unrestricted statements](PairAll.lean) and the refactored [74-step comparison](TwelveAll.lean). Fresh kernel replays of `PairAll` and `TwelveAll` included their imports. The [paired audit](verify_pair259.py) checked 125 declarations, 26 snapshots, eight panels, both stored trace hashes, both survey records and ten negative tests. The [general audit](verify_pair_all.py) checked 34 declarations including the projection lemma, crop, turn theorems and exact interval bounds. The documented imports and examples were compiled separately.

An independent count-based replay of both blank walks compared the union of the departure sets with the predicted four edges at **6,397 consecutive starts** and across **136 closed intervals**. This checks the formula at boundaries and between them. The infinite statement rests on the Lean proof. The original 28-cell rectangle works for starts 259–309 inclusive. It remains valid after it ceases to be minimal at 292.

For the mirror comparison the [pinned McNamara checker](PAIR259.md#flexibility-and-previous-reports) rejected all 259 earlier starts on each walk, accepted each of the first 78 or 82 starts from 259 respectively, and reproduced the two published witnesses at 428 and 436. This comparison uses reconstructed snapshots and the original Python checker. Lean proves the properties of the stated rectangle predicate. Equivalence of the external implementation, its file formats and its coordinate conversion to the Lean definitions has not been formally verified.

## Static review

Two read-only Claude Code CLI reviews used `claude-opus-5-5` with tools disabled. They did not compile Lean or conduct a priority search. The first examined the obstruction, exact interval formula and quantifiers. It found no substantive mathematical error and raised four presentation or evidence questions.

* The proof previously needed only one discrepant site. [`three_conflicts`](PairAll.lean#L72) now computes the full list on the actual tapes.
* The table now specifies the least **observational** period. Separate [turn-period proofs](PairAll.lean#L58) classify all starts and positive lags. The nonzero drift hypothesis in [`turns_iff_pose`](Corner/Turns.lean) prevents a hidden rotation of the headings.
* The 78-step walk alone suffices for the endpoint proof when the first start is 259. The general interval uses the slower walk for the west and south edges. The [note](PAIR-ALL.md) now gives all four witnesses.
* The displayed endpoints are inclusive. Lean stores a southwest corner and dimensions, testing the upper edges with strict inequalities.

The second review examined the new turn argument and [projected lag bound](Corner.lean). It confirmed the reasoning and pointed out that the geometric argument could apply beyond blank cyclic walks. The Lean statements here use the square-grid blank orbit. No broader formal claim is made. Earlier attribution and the distinction between a successful sample and a first certificate are retained.

## Frontier audit

An independent check against the pinned [Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) matched the 886-case inventory, all 14 source hashes and their local adaptations. It decoded the byte panels, replayed 573 packed intervals with 36,330 departures and grouped visits by translating each cell repeatedly until it left the enclosing box. This provides a separate check on the residue computation.

The [14 numerical replays](frontier3048-replay.csv) cover **41,318,492,106 moves**. They checked 7,739 rays and 69,809 comparisons, with 34,937 distinct sites summed by spelling. Each flagged-site corruption was rejected. The two shortest walks were simulated a second time. The Lean verifier checked 156 named declarations, all 3,598 prefix snapshots, the transferred opening, 28 exact and line phase lists, nine survey fields per row and the lengths of all 838 scheduled prefixes. Large decimal boards are decoded in bounded chunks. The export reader restores the previous CSV field limit after parsing.

The M5 build of `Frontier3048.Verified` and `Frontier.Export` completed 4,127 Lake jobs including cached dependencies. The kernel checker replayed all **186 new frontier and control modules**, including the 14 adapted cases, against their built imports. All 186 source digests matched the local files. A fresh replay of the entire historical frontier dependency tree was not run here. The [CI command](../../.github/workflows/check.yml) requests it. The frontier classifications still require formal proofs of their blank entrances.

## Control, benchmark and ledger

* The [control](MEGA4.md) audit covered 4,299 declarations and compared 4,108 snapshots at 4,102 times, including all five first exits. The head can land outside a frame on the last move because the write is at the departure. Lean proves the nonzero support count. The distinct departure count is numerical.
* The [incremental study](INCREMENTAL.md) covers 112 Lake builds and 192 fresh imports, measured in four rounds on one M5 Pro. The nine distinct edited or unedited proof variants agreed on 68 snapshots and proved the 557,056-move endpoint. An altered tile failed. Independent checks reproduced 66 summary rows and rejected 112 malformed inputs. The measured differences are workload-specific.
* Both Macs produced byte-identical 4,880-row ledgers and all six tracker CSVs. The earlier four case CSVs and the translation CSV remained unchanged. Offline browser tests covered 21 filters and CSV selections, 127 starts for the pair, eleven alignment settings, the earlier comparison displays, 1,308 phase choices and 1,636 linked local comparisons. Desktop and narrow layouts were inspected.

## Next candidate

The [Atlas row for LLLLLLRRRRLRL](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L354) gives 210, 211 and 233 with lag 180 and drift (2,2). A **numerical** scan of the tight departure boxes at this lag and drift first passes at **291**, on [2,6] × [−1,6]. At 233 the phase at (1,−1) is 1. At 413 the translated site (3,1) holds 4. The departures at 290 and 302 are (1,3) and (3,−1). Both lie in [233,323), so the [projected bound](CORNER.md#a-lag-bound-for-larger-drifts) would suffice once the observations, snapshots and later certificate are proved. The [worked Lean example](CORNER.md#a-lag-bound-for-larger-drifts) checks that these hypotheses imply the lower bound. There is no unconditional classification for this rule in the current ledger.
