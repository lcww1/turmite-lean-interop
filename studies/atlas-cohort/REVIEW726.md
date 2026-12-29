# Review of the 55 cases and local computations

29 December 2026 · [Results](FRONTIER726.md) · [Local study](LOCAL.md) · [Progress](PROGRESS.md)

## Independent checks

A separate Codex agent read the pinned Atlas Git objects. It reconstructed the 886 frontier spellings and selected the additional 55 by lag alone. It checked the original file hashes, 585 packed intervals, signed displacement, masked cycle closure, minimal movement lag, primitivity and the alternative offsets. It independently grouped the 35,706 departures by full drift and by line and compared all nine survey fields. The exact and coarser minima agreed with the respective exports.

The numerical campaign started all 55 rules on blank tapes and ran 137,114,358,377 moves. The checker matched the saved boards to the Lean export and to the [receipts](frontier726-replay.csv), including 242,430 phase comparisons over 8,929 rays. Corrupting one required phase per word caused rejection. This evidence does not discharge the blank entrance premises.

Other agents implemented the widened long control, the local replay theorems and tests, and the timing comparison. Each of the nine timed modules compiled and passed module replay. The benchmark validates the source hashes and arithmetic. A recorded duration remains a measurement on a particular machine.

## Claude Code review

Two read-only Claude Code CLI reviews used model identifier `claude-opus-5-5` with tools disabled. The first considered proposed proof sources and possible failure modes. The second reviewed the draft reports against selected Lean and Python sources and the timing table. These were source reviews. The model did not run the tools, verify the literature or review the subsequent 1,327-move transfer.

| Question | Resolution |
| --- | --- |
| Does a local certificate identify an actual earlier occurrence? | The general theorem works for any matching source. The new [log](LocalStudy/Occurrences.lean) separately proves the earlier and later observations on the blank path, nonzero shifts, ordered disjoint target blocks and per-word totals. The [generator comparison](verify_726.py) links individual entries to the proof leaves. |
| Could damaged data pass? | [Tests on real inputs](LocalStudy/Reject.lean) drop a required departure cell, change the translation and erase the input or output board. Every borrowed opening rejects both a reduced phase bound and a duplicated site list. The [64-step example](LocalStudy/TurnExample.lean) also rejects incorrect visit counts and target phases. |
| Are the blank claims clear? | [Record.Hit](Frontier/Record.lean) suffices for the blank theorem. Supplying the remaining walk from a scheduled prefix is another way to prove entrance. The original 20 panel-only proofs are separate from the 670 prefixes. The numerical and Lean claims are listed separately. |
| What is being counted? | Each transferred target segment contributes its duration once. The 64-move example and alternative 93-move replay are outside the batch counts. The 31-move example overlaps the 43. The separate cross-rule extension replaces an earlier prefix. Search maxima are computational. |
| Are timings representative? | The report gives all three methods, source-check costs, host load and the effect of removing group 1. A single run per method and group leaves startup and load effects unresolved. No speedup or general slowdown is inferred. |

## Verification run

* The root library verifier passed with fresh kernel replay, including the downstream import example. The [local guide](../../docs/LocalReplay.md) example compiled.
* An isolated source checkout rebuilt the cumulative study. The [main verifier](verify_726.py) passed 557 named axiom checks, matched 1,690 batch snapshots, all 271 translations, ten extra control states and the transferred endpoint. The [continuation verifier](verify_continue.py) passed 155 named checks and reconstructed all 129 snapshots. These counts can overlap.
* Fresh kernel replays covered `Continue`, `Frontier726.Reuse`, `Frontier726.Comparisons` and `LocalStudy.TurnExample` with their dependencies. Additional modules including the cumulative statements, occurrence log and longer transfer passed ordinary kernel replay against built imports. The [workflow](../../.github/workflows/check.yml) requests one cumulative `--fresh` check. That single full-history run was not repeated locally.
* The saved-tape run checked all 55 entrances. A separate numerical replay started the two shortest again. The ledger checks the survey crosswalk and the [viewer](tracker.py) checks the per-word reuse totals. The offline browser tests cover all ten filters, the 55 new views, the 77 earlier planning views and filtered CSV sizes.
