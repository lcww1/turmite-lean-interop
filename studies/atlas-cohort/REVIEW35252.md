# Review of the 62 proofs and the completed prepared frontier

30 December 2026 · [Note](SHORT62.md) · [Census](Short62.lean) · [Explorer](short62.html) · [Four priorities](PROGRESS.md)

## Credit and scope

The [Turmite Highway Atlas at 538579e](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) already gives the literal rules, motion, periods and three dynamical clocks. Retain its individual discoverer, project and volunteer credits when reusing a row. We claim no discovery of these highways. The 62-member selection appeared in our [previous forecast](short-62.csv). The preceding [gap scan](gap-scan.csv) already predicted the fourth clocks numerically.

Tim McNamara supplied the [translated-cycler criterion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/) and discussed the difference between checking a full box and [checking the cells that will be read](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/). Our [earlier review](REVIEW24504.md) traces related work and attribution. Reversibility of these ants is standard. See Gajardo, Lutfalla and Rao, [*Ants on the highway*, p. 3](https://arxiv.org/pdf/2409.10124#page=3).

What this study adds to the project is a checked consequence of that reversibility at an exact positive observation boundary, a sharper count of box runs when the predecessor is outside, and complete blank proofs of the start sets and visit classifications on a fixed sample. The long examples add conditional schedules for all multipliers. These are specific contributions relative to the cited material. The review is limited and establishes no general priority claim.

## Attempts to falsify the conclusions

* **A successful late rectangle might miss an earlier one.** Each [profile](Short62/Proof.lean) checks both sides of the claimed threshold. The [spectrum](Short62/Spectrum.lean) excludes *all* lags before *T*, then reduces any successful multiple to the least lag. The tests include a delay greater than one period and reject a threshold off by one in either direction.
* **A hand-picked box or phase offset might inflate a count.** A [record](Short62/Diagnostics.lean) requires an actual minimal hull. Its membership is unique. The [grouped minimum](../../TurmiteInterop/GroupedVisits.lean) covers every occupied displacement class. The first positive offset must match for that many turns and all smaller positive offsets must fail.
* **The previous departure might explain all delays.** Thirteen counterexamples omit it. [The second witness](Short62/Other.lean) follows from failure and convexity of the coordinate intervals. The 33 cases containing the predecessor may have additional witnesses too.
* **Counting every failed start might hide a gap.** The threshold proof covers every integer start separately. The absence of interruptions applies only to the 62. The [three longer cases](GAP-TYPES.md) distinguish the local entrance hypothesis from the extra field hypothesis for large multipliers. The latter is essential to the stated proof. Whether weaker data suffice remains open.
* **Classification might survive a cyclic shift.** Among the 886 prepared records [two pairs change outcome](FRONTIER35252.md). These comparisons use each spelling’s own path and tape. They do not assert that renaming the phases of a fixed configuration changes its motion.

Claude Code reviewed the predecessor argument and suggested the positive incoming component, now proved in [Immediate](Short62/Immediate.lean). Gemini Antigravity reviewed the proposed interface and flagged possible omissions concerning early starts, changes of lag, minima and hulls. The checks above address these questions. Both reviews were advisory and took place during development.

## Reproduction

Use Lean 4.37.1 in `studies/atlas-cohort`. The pilot imports only the first 13 examples. The full check regenerates the proposed Lean source in memory, compares it to the saved modules, checks axiom reports, compares the survey, reruns a separate complex-coordinate simulation, and compares the exported CSV with both the saved file and the interactive data.

```sh
python3 -B verify_short62.py --pilot
python3 -B verify_short62.py --fresh
python3 -B verify_gap_types.py --numerical --fresh
```

For the optional external audit, supply the pinned Atlas CSV and a local checkout containing [McNamara’s archived decider](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider). Neither is needed by Lean.

```sh
python3 -B verify_short62.py --atlas /path/to/highways.csv --decider /path/to/turmite-autoresearch
```

The audit checks the file hashes, the three Atlas clocks, lag and drift. For each word we sampled *T − 1*, all *R − T* failures, *R*, *R + 1* and *R + p*. The original checker reproduced every endpoint and decision for these 5,080 starts and their reflections, **10,160 comparisons**. We use its downward vertical coordinate and reflect horizontally when exchanging L and R. The finite tests supplement the universal Lean result. The display simulates the head and both boards independently from blank. It projects conflicts into the first box to show why a decision changes.

See [the two panels](FRONTIER35252.md) and [the long control](MEGA40.md) for the larger builds and their separate audits. The [combined ledger](PROGRESS.md) is a computational join checked by literal word and exported fields. It is distinct from the individual Lean censuses. A finite prefix and a numerical match do not discharge the entrance hypotheses. The direct multipliers and their simultaneous cutoff theorems for the three gap examples retain both hypotheses.
