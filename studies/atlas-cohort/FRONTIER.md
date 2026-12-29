# The 19 rigid frontier cases and a flexible control

**Follow-up.** The [short frontier study](SHORT.md) completed the next 126 conditional classifications and verified two other walks from blank. See [current totals](PROGRESS.md). This page records the original 20 cases.

[Classification proofs](Frontier.lean) · [Finite entrance tests](Frontier/Windows.lean) · [Replay records](frontier-replay.csv) · [Progress](PROGRESS.md)

The illustrated Atlas survey predicts rigidity for **19 of the 886** primitive words with a frontier certificate. Lean now proves rigidity for the prepared paths of all 19, and flexibility for one control. For each corresponding **blank path**, the theorem requires an entrance condition on that very walk. Numerical replays matched all 20 entrances. The [3,171-row census](README.md) and its separate rigid control remain the unconditional blank results.

## Two contrasting rules

| Literal word | Blank moves to entrance | Least positional lag | Signed drift | Minimum visits | Outcome |
| --- | ---: | ---: | --- | ---: | --- |
| LLRRLLRLLLLR | 335,491,415 | 66 | (−1,−1) | 1 | Flexible |
| LLLRLLRRRLRR | 107,097,551 | 196 | (−2,2) | 3 | Rigid |

For the first word, phases zero and one both start with L. A cell visited just once admits a choice. On the same path, compatible initial tapes can realise every positive multiple of 66 as the least observation period, or have no observational highway. For the second word, only phase zero starts with LLL. Every compatible tape has least observation period 196, with a common sufficient cut for repetition. The path includes all steps from the specified initial pose. Alternative initial tapes may have infinite support.

The two prepared starts use the finite panels in the certificates, including their original positions and headings. Each prepared path starts at its own time zero. A blank start is at the origin, facing north, on an all-zero tape. Its entrance clock counts completed physical moves. These results give sufficient translation cuts. They do not claim the earliest onsets.

## What the kernel checks

1. The [original propagation argument](Frontier/Atlas/Propagation.lean) proves a repeating tail whenever the pose and required forward rays match the prepared state. [Block.lean](Frontier/Block.lean) recovers the chronological departures on the actual walk. It also converts copy and phase indices to a translation at every step.
2. The new [least-lag test](../../docs/LeastTranslation.md) excludes every shorter fundamental period using only positions. For the 196-step example, the displacement in the first 98 moves is (−3,1). Two such copies cannot yield (−2,2).
3. The [visit-count theorem](../../docs/VisitCount.md) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean) give the late-site minimum from one block. [Classification.lean](Frontier/Classification.lean) applies the rotation test to a sufficiently late block outside the finite initial paint, even for the prepared starts. The classification quantifies over all valid tapes following the same path.
4. [Frontier.lean](Frontier.lean) proves distinctness, primitivity and totals for the [explicit list](Frontier/Roster.lean). The [record interface](Frontier/Record.lean) gives least lag, drift, minimum and classification for each panel, and the same conclusions for its blank path under its own entrance premise. No other case's entrance is assumed.
5. [Window.entry_iff](Frontier/Entrance.lean) reduces infinite ray agreement to finite checks. Assume all blank departures before the clock fell within the stated rectangle. The blank tape is still zero outside it. Every required ray eventually leaves both the rectangle and the packed panel permanently. Lean checks all [20 cutoffs](Frontier/Windows.lean) and proves that checking the pose and the listed symbols suffices.

The remaining proof obligation for each blank start is to establish the write bound and the finite report on the actual orbit. A proof of the original entrance directly would also suffice. Neither the numerical replay nor the survey is a premise in a prepared-path theorem.

## Independent numerical check

The [C++17 walker](replay_frontier.cpp) starts each word from blank. It reads before incrementing, turns, writes and moves. It fails if a departure would exceed its allocated square. The [Python verifier](verify_frontier.py) reconstructs the rays from the panel mask, checks the pose and compares the two tapes through the enclosing rectangle. It checks the exact ordered list exported by Lean, including overlaps. Changing one active panel byte in each case caused the comparison to fail.

| All 20 walks | Count |
| --- | ---: |
| Physical moves | 40,837,431,531 |
| Forward rays | 1,855 |
| Cell comparisons, counting repeated coordinates | 112,228 |
| Distinct coordinates counted separately per rule | 42,908 |

The [receipt](frontier-replay.csv) records the pose, inclusive bounds on writes, comparison counts and SHA-256 of each enclosing tape rectangle. Each byte is a phase. Rows run south to north and columns west to east. Heading codes 0 through 3 mean north, east, south and west. The counts above are numerical. The [pilot proofs](Frontier/Pilot.lean) also establish the two individual list lengths of 228 and 1,533 in Lean.

## Reproduction

Run from the repository root with Lean 4.37.1 and Python 3.10 or later.

```sh
python3 -B studies/atlas-cohort/verify_frontier.py --fresh
```

Add `--replay` to compile the independent walker with C++17 and repeat the two pilot walks. Add `--all-replays` instead to repeat all 20. The proof checks run without a C++ compiler. The separate Atlas CI job runs the proofs and the two pilot replays.

The verifier checks source hashes, reconstructs the extra witness files and roster in memory, audits 119 declarations, compiles the [client examples](../../docs/LeastTranslation.md) and compares every exported survey field. The optional fresh replay covers the complete import closure. From the study directory, build `lake build Frontier.Windows` before importing `Frontier.Windows`.

## Cost and next batch

The 20 periods cover 5,310 departures. The 866 remaining predicted flexible cases have median period 324 and maximum 35,252. There are 126 with period at most 196. A useful next test is to port those 126 with the same checks, tracking proof cost separately from the cost of proving each blank entrance.

On the M2 MacBook Air, checking the two pilot declarations and finite windows with dependencies built took 10.12 seconds using the direct minimum check and 2.94 seconds using the grouped checker. Peak resident memory fell from 1.43 GB to 0.57 GB. These are single local timings under background load. They are insufficient to project costs for the longest periods.

## Sources and selection

Liam Welsh’s [Atlas revision 538579e](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean) supplies the MIT-licensed cases. The [list of 886 spellings](frontier-words.txt) uses all filenames under `Cases`, in Git tree order with the suffix removed. The 838 entries in the upstream `AllCases.lean` omit the three other groups of 21, 20 and seven. The verifier checks the list digest and selects the rigid rows by the [pinned survey](../primitive-highways/survey/). Matching the external lists to the formal roster is a computational check. The selection favours rigidity by construction.

The port replaces the one-line physical import with the existing walker, qualifies module imports and moves axiom reporting to the verifier. Reversing these edits recovers the original bytes. See the [additional source hashes](frontier-sources.csv), [upstream entrance conditions](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/FRONTIER.md), [data attribution](../primitive-highways/survey/README.md#attribution) and [credits to Jillhewar, Ke and McNamara](../../NOTICE.md#fixed-path-classification-and-survey).
