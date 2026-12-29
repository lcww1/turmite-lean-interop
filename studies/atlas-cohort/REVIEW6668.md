# Verification record for the single-right family and lag 6,668

29 December 2026 · [Research note](SINGLE-RIGHT.md) · [Lean](SingleRight.lean) · [Frontier](FRONTIER6668.md) · [Progress](PROGRESS.md)

## Prior literature and scope

We searched for the one-right-turn and reflected one-left-turn families, their periods, blank starts and onsets. Searches included arXiv, the web and available TurmiteLean, Atlas and McNamara repository material. Terms included L^kR, LLLR, RRRRL, “harmonic highway”, “16k + 4” and combinations of “blank”, “period”, “onset” and “trace”. We inspected the original papers and the pinned data and checker. Index coverage and notation vary. The search cannot certify priority.

| Source | What the comparison supports |
| --- | --- |
| Gajardo, Lutfalla and Rao, [§4](https://arxiv.org/pdf/2409.10124#page=8) | Elementary cycles, almost-highway words, seeded fundamental and harmonic constructions, even variants, the exceptional LLR case and an odd-exponent extension. Theorem 1 explicitly uses complementary indices 1 and 2*r* − 1. |
| Lutfalla, [Fig. 5 and §4](https://arxiv.org/pdf/2506.10482#page=5) | The blank LLLR simple highway and a family of traces for odd exponents, including 3. Changing the background phase matters. |
| [Pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) and the Langton’s Ant Project | Earlier reports of the two newly covered literal rows. The Atlas lists their clocks, lags and displacements. |
| Tim McNamara, [rectangle experiment](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/) and [archived results](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv) | Criterion, sampled successful certificates and earlier onset column for mirrored words. The sampling schedule does not locate the first success. |

We attribute the patterns, cycle idea, period families and rectangle criterion to prior work. The [note](SINGLE-RIGHT.md) states what we verified about the literal phase-zero start, including its phase word, three sharp clocks across four predicates, minimum panel at the first clock and full-drift visit counts. We make no claim of equality of entire tapes with a published seed or classification of all finite initial configurations.

## Proof and independent checks

* Lean 4.37.1 built [`SingleRight`](SingleRight.lean) and `leanchecker --fresh` replayed the import closure on both Macs. The [verifier](verify_single_right.py) checked 70 named declarations against the ordinary axiom allowlist and 28 examples. Negative examples include invalid right turns, too many square laps, an early reading at double period, an early rectangle and the exceptional exponent 2. A million-left-turn instantiation uses the same theorem.
* An independent Python walk checked exponents 3 through 128, reflection, each threshold for the first four multiples, the two phase words in order over four periods, first panel extrema and the ten-class histogram. The comparison of [`piece`](SingleRight/Trace.lean) with the printed notation on page 9 of the source is a manual mathematical transcription.
* The archive at `a9dfa4db41fd804621538207b652c955bd8db982` supplied 54 records for the nine mirrors. The original Python checker matched all 2,628 **new inputs**. Of these, 1,431 failed the pose condition, 153 failed overlap, and 1,044 passed. The two simulators matched the complete sparse tapes and poses. Every last failure was in overlap. The existing 471-start experiment for the 13-letter rule also passed after parameterising the comparison driver by displacement.
* The [region argument](Corner/Region.lean) now underlies the [northeast wrappers](Corner/Quadrant.lean). The [13-letter regression](verify_thirteen_all.py) passed a fresh replay, 25 named checks, six literal hull examples, 3,605 combinations of lag and start, and 950 interval cases.

Three read-only Claude Code reviews used supplied source and paper excerpts. They prompted a sharper statement of the minimum, an explicit cutoff check, a clause-by-clause comparison, accounting for the two missing exponents and the exact trace comparison. We checked concerns against the full sources. Theorem 2 covers even variants and Fig. 5 documents blank LLLR. The projection proof uses `corner_bound_projected` independently of exact lag divisibility. The [turn proof](SingleRight/Lags.lean) uses `turns_iff_pose` and the actual half-period obstruction. Its argument does not require a unit drift. The final review checked the order, lengths and cyclic shift of the two words. These AI reviews carry no formal or independent human sign-off.

## Atlas, long control and representation

The [seven new panels](FRONTIER6668.md) have 37,220 departures. The study checked all 7,175 snapshots, 130 named declarations, the generated source hashes, 105 alternative phase limits and the combined 856-entry schedule. All 40 new panel and schedule modules passed kernel replay against built dependencies. Independent numerical replay used 17,404,838,004 moves, 4,806 rays and 29,677 comparisons. The seven damaged-phase tests were rejected. Blank proofs stop at 1,048,576 moves for each new rule. The [receipt comparison](frontier6668-replay.csv) cannot close an entrance hypothesis in Lean.

The [long control](MEGA16.md) certified nine additional exits and 73,577 nonzero cells. All 525 new modules passed kernel replay. Independent checks compared 16,404 snapshots at 16,394 times, including both frames at each exit and the compact representation at the end. The control verifier checked 17,044 named declarations and 15 invalid plans. The independent departure-site total is numerical. The general [representation result](Balance/Encode.lean) also gives [an exact 99,840-cell minimum](Balance/Sixteen.lean) at 16,777,216 moves. That application passed three axiom and four example checks, including wrong size, origin and bit width.

The [balanced trials](BALANCE.md) checked 48 measured processes across both clocks, 36 proof linkage checks and 1,198 malformed-data tests. The two segmented methods gave equal compiled theorem expressions for 58 declarations at the earlier endpoint and 68 at the later one. The theorem audit covered 11 declarations and seven examples. Other jobs and swapping affected the timings. Treat the compilation memory reduction as the strongest finding and keep compiler and replay measurements separate.

## Reproduction boundary

Two integrated runs produced byte-identical 4,880-row ledgers, HTML and CSV exports. Offline browser checks exercised all 25 filter downloads, 1,578 phase choices, 1,636 linked comparisons, the previous onset examples and the family controls. The separate [interactive illustration](single-right.html) passed 216 combinations of exponent, lag, orientation and start at each of two viewport widths. Both viewers use local data.

The long frontier and control checks replayed the new modules with previously built dependencies. A fresh kernel replay of **every historical** frontier dependency and a hosted Linux CI run were outside this local run. See [verification commands](../../docs/Verification.md). The ledger combines Lean lists with external CSVs computationally. Theorems apply to the explicit lists in Lean. The family has no finite survey restriction.
