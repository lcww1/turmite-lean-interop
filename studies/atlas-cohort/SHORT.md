# Short frontier periods and verified blank replay

[Next 171 cases](FRONTIER256.md) · [Progress](PROGRESS.md) · [126-row census](ShortFrontier.lean) · [Checkpoint API](../../docs/SegmentedReplay.md) · [Numerical receipts](short-replay.csv)

## Results

The study covers the 126 previously unchecked flexible candidates through positional lag 196 in the pinned frontier inventory. Lean proves each prepared path flexible, including the least positional lag, signed displacement and minimum visit count. For the corresponding blank paths the classifications still require the measured entrance. Lean verifies the first **256 moves of every one** and reduces each remaining obligation to a walk starting from the certified checkpoint.

Two further Atlas rules outside the frontier inventory now have **unconditional proofs from blank** through the same interface.

| Literal rule | Moves to verified entrance | Segments | Least positional lag | Signed drift | Late-site minimum | Classification |
| --- | ---: | ---: | ---: | --- | ---: | --- |
| [LR](Segmented/LR.lean) | 9,977 | 39 | 104 | (2,−2) | 1 | Rigid |
| [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) | 177 | 3 | 148 | (2,2) | 1 | Flexible |

Both are primitive. For LR, the first turn L occurs only at phase zero. Every compatible tape following the blank path has least observation period 104. In the second rule phases zero and one both give L. The same whole path admits every positive multiple of 148 as a least observation period, and a compatible tape with no observational highway. These alternatives allow infinite initial support. The entrance clocks are sufficient cuts. This study does not assert earliest onset.

## The 126 frontier records

The [new census](ShortFrontier.lean) totals 18,944 departures across the certified periods. Together with the [first 20](FRONTIER.md) the formal list has 146 distinct primitive spellings, with 127 flexible and 19 rigid. The theorems count spellings. Several spellings may share geometry.

| Minimum total visits to a late site | New rules | Flexible under the entrance condition |
| ---: | ---: | ---: |
| 1 | 79 | 79 |
| 2 | 39 | 39 |
| 3 | 7 | 7 |
| 5 | 1 | 1 |
| **Total** | **126** | **126** |

The first study already included the flexible control LLRRLLRLLLLR and five rigid cases through lag 196. All six are excluded from the 126. Together the two studies cover all 132 frontier entries through lag 196. Selection against the external survey is a separate computational check. The verifier takes every remaining frontier entry through 196 and checks that the selected list matches it exactly.

Each case reuses the original Atlas propagation proof. The [finite windows](ShortFrontier/Windows.lean) bound the ray comparisons, the [least-lag test](../../docs/LeastTranslation.md) checks the period and the [grouped minimum](../../TurmiteInterop/GroupedVisits.lean) supplies the hypothesis of the rotation criterion. The kernel checks all proposed measurements.

## What has been replayed

| Check | Coverage | Evidence |
| --- | ---: | --- |
| C++ blank walks to the 126 entrances | 195,572,938,436 moves | Numerical |
| Forward-ray comparisons | 417,587 comparisons on 6,756 rays, with 138,220 distinct sites summed by rule | Numerical, checked against the ordered Lean target lists |
| Blank prefixes for these same 126 walks | 32,256 moves in 252 checked segments | Lean |
| Remaining suffixes to those entrances | 195,572,906,180 moves | Still to certify in Lean |
| Separate LR and LLLLLLRRLRL blank walks | 10,154 moves in 42 segments | Lean |

The first 256 moves are included in the numerical total. Each [seed](ShortFrontier/Seed.lean) includes both the 128- and 256-move snapshots. Lean checks all phases, including cells off the eventual path. [Exact roster equality and the resume theorem](ShortFrontier/Resume.lean) ensure each candidate has the correct checkpoint. The original blank start, absolute clock and observation alphabet are preserved.

The [remaining obligation](Frontier/Resume.lean) specifies the suffix write bound, endpoint pose and symbols at the required sites. [Window.entry_iff](Frontier/Entrance.lean) supplies the infinite agreement beyond the checked rectangle. The two completed walks discharge these requirements using [Window.replay_entry and Evidence.of_replay](Frontier/Replay.lean). [Negative tests](Segmented.lean) cover a changed board bit away from the head, a wrong heading, an incorrect clock, a repeated checkpoint, a failed write and insufficient phase width.

[Snapshot generation](generate_segments.py) is untrusted. Each independent segment is checked with kernel reduction. The current implementation packs a whole rectangular board into one natural number, so both checkpoint size and write costs grow with area. The two complete examples establish feasibility on short walks. Scaling to the frontier transients will require separate measurements.

## Reproduce

From the repository root with the pinned Lean release, Lake and Python 3.10 or later, run

```sh
python3 -B studies/atlas-cohort/verify_short.py --fresh
```

The verifier recovers the source digests, regenerates proof inputs, builds the Lean modules, audits 721 declarations, compiles the [client example](../../docs/SegmentedReplay.md) and checks the nine survey fields for all 128 new results. It checks receipt summaries against the formal export. The fresh option replays the entire proof closure. The reusable library does not import this optional study.

* Add `--replay` for the two shortest numerical walks or `--all-replays` for all 126. Both require a C++17 compiler. The latter runs serially and takes substantially longer.
* Alternatively, `--tapes DIRECTORY` checks stored outputs from [the walker](replay_frontier.cpp), named `RULE.tape`. Each numerical test checks the full rectangle digest and deliberately corrupts one required phase to test rejection.
* Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv` to join all proof exports to the survey. This report records proof status and the outstanding suffix length for each short frontier case. It is a file comparison, separate from the formal censuses.
* In the study, use `import ShortFrontier.Checked` for the full proof set, `import Segmented` for just the complete examples, or `import TurmiteInterop.SegmentedReplay` for the reusable API.

## Provenance

The [source manifest](short-sources.csv) pins 126 MIT-licensed case files from [Liam Welsh's Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The [prior port](FRONTIER.md#sources-and-selection) explains the module adaptations and physical conventions. The [survey data terms](../primitive-highways/survey/README.md#attribution) and [research credits](../../NOTICE.md) apply.

The two completed examples use previously reported highways. The pinned [Atlas catalogue](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits the Langton's Ant Project, Gajardo, Lutfalla and Rao for the classical case, and records [McNamara's earlier rectangle check](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L1395) for LLLLLLRRLRL. Our checks concern exact replay and the classification of compatible observations on these paths.
