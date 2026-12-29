# Review of the 24 panels, blank proof, control and timings

29 December 2026 · [Classifications](FRONTIER1662.md) · [Three onsets](ELEVEN.md) · [Control](MEGA.md) · [Spacing](CROSS.md) · [Four priorities](PROGRESS.md)

## Frontier

The verification used the Atlas at commit [538579e](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6). A separate Python implementation reconstructed the 886-word inventory from the pinned Git objects and selected the next 24 by lag. It checked the 24 hashes, all 567 packed intervals, masked closure, signed displacement, absence of shorter rotations of the step sequence, visits and nine survey fields. For the class counts it translated each departure beyond the boundary of the block along the full displacement and grouped equal exit cells. The match to the external survey is computational. Lean proves its census over explicit lists.

On the M5 the 24 simulations from blank to their proposed clocks totalled 51,687,342,196 moves. The [stored receipts](frontier1662-replay.csv) and the saved tapes agreed with the Lean export on all 24 poses and 112,550 phase comparisons. A deliberately altered required phase bit caused rejection in each of 24 trials. The finite replay to the proposed clocks remains numerical.

The [frontier verifier](verify_1662.py) passed 224 named axiom checks and compared the schedule to the previous one. A second walk using unreduced visit counts and direction vectors supplied 1,560 complete states for the Lean equality checks. The [shared verifier](verify_direct.py) also checked all three transfers, all 48 offset lists and all 360 first mismatches. The previous batch still matched its 1,023 states, 13 transfers and 62 lists after factoring out these checks.

## Separate studies

* The [eleven-letter verifier](verify_eleven.py) passed 44 named axiom checks, 11 complete snapshots, four negative tests and the pinned Atlas trace comparison. McNamara’s unmodified Python checker rejected starts 178 and 179 and accepted 180 and 646. His record reports the sampled success at 646. Lean proves the lower bound on all rectangle placements at this lag and drift independently of the external code. The [study](ELEVEN.md) distinguishes the original mirror from the literal Atlas word.
* The [control verifier](verify_mega.py) passed 1,113 named axiom checks and matched 1,032 complete snapshots at 1,028 times. The earlier control still passed its 1,118 checks and 1,034 snapshots after the shared generator changes. These declaration counts can overlap.
* The [timing audit](benchmark_cross.py) covered all 48 timed compilations and separate replays. The [additional proof check](verify_cross.py) linked all nine distinct timed sources to the earlier 32,768-move walks. A second reconstruction compared 1,984 states, and the timing audit rejected 35 malformed inputs. The M2 and M5 reproduced the same report and profiles from the recorded measurements. Execution time and resident memory are empirical.

## Claude Code review

Two read-only reviews used the Claude Code CLI (`claude-opus-5-5`) with tools disabled. One considered the reports, selected source files and raw cross-rule timings. The other examined the onset argument. They performed no kernel checks or literature search. Both agreed on the one-corner obstruction and the lower bound of 180.

The broader review interpreted 174 as a possible onset. Checking the pinned [Atlas fields](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L114) established that it is the volunteer highway identifier. The text now names the Atlas as the source for 178 and 179, gives both conventions for the reflected panel, and explains which proof is obtained by reflection. The frontier report links directly to the two displacement-class sources and specifies the scope of the survey check.

The timing review prompted a per-rule breakdown of median memory changes and a qualification about timing variation. The two frames under discussion have equal area and different dimensions. The shorter timing runs used 128 × 112 and the longer prefix proofs used 112 × 128.

## Reproduction and tracker

The combined proof compiled independently on two Macs. The isolated M5 tree reused a build cache through lag 1,296 and built the additions. Its 122 changed or new Lean files matched the local sources. A fresh kernel replay of `Frontier1662.Comparisons` covered the 24 adapted Atlas cases and their comparison batches. On the M5, replay against built imports passed for all 49 modules in `Frontier1662` and for `Frontier1296.Cross`. The four data exporters ran on both machines. Separate fresh replays passed for `Mega` with its entire control history, the final `Eleven` including both area lemmas, and `Frontier1296.Cross`. The M5 independently simulated the two shortest new entrances at 135,847,586 and 153,703,899 moves, and reproduced the complete ledger, offline HTML and four viewer CSVs byte for byte. The [workflow](../../.github/workflows/check.yml) requests one cumulative `--fresh` replay of `Frontier1662.Verified`. This larger replay of the entire history was not run locally.

The [tracker](tracker.py) passed browser checks of all 17 filters and their CSV sizes, 821 starting phase choices across the two most recent batches, 267 detail views, both illustrated examples, three onset comparisons and 1,636 linked trace comparisons. Additional tests rejected 24 malformed inputs. The three previous CSV exports remained byte-identical.
