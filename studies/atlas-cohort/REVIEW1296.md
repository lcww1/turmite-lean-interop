# Review of the 31 panels, long control and checkpoint spacings

29 December 2026 · [Classifications](FRONTIER1296.md) · [Control](OCTA.md) · [Checkpoint comparison](SPACING.md) · [Four priorities](PROGRESS.md)

## Independent checks

A separate Codex agent reconstructed the 31 additions from the pinned Atlas Git objects by period and checked the source hashes and the survey fields. The checks included 574 packed intervals, the displacement and closure, least positional lag, primitivity, visits and phase choices. Lean proves results for explicit lists. The match to the external catalogue remains a computational check.

For the 31 numerical entrances the M5 walked 56,169,233,824 moves from blank. All poses and 219,997 ordered phase comparisons across 9,640 rays matched. Flipping a required phase bit in the expected data for each rule caused all 31 comparisons to fail as intended. The [receipts](frontier1296-replay.csv) record the original matches. The [reproduction instructions](FRONTIER1296.md#reproduction) distinguish a two-rule sample, the complete run and checking saved tapes. The new formal proofs from blank cover 32,768 moves per spelling.

Separate agents developed the [long control](OCTA.md) and [timing harness](benchmark_spacing.py). The control audit compared 1,034 full snapshots at 1,029 distinct times with a walk storing unreduced visit counts, including both representations of all four frame changes and the compact endpoint. The spacing audit checked the 65 common checkpoints against the earlier control. A second reconstruction checked all 129 states at the finest spacing.

## Claude Code review

A read-only Claude Code CLI review (`claude-opus-5-5`, tools disabled) examined selected source, draft reports and measurements. It checked the spacing tables, schedule arithmetic, frame dimensions, splits and phase example. It did no kernel replay or literature search. The following changes address its questions.

| Question | Resolution |
| --- | --- |
| Which claims hold for each initial condition? | Checked both clauses of [`Flexible`](Frontier/Classification.lean#L13-L17). The overview now separates prepared panels from the conditional blank-path result and names the option for replaying every entrance. |
| How do lines, keys and counts correspond? | Explained the two representatives on a line and the deductions from `line_counts`, `line_subset`, `alternatives` and the worked example. The split of 13 transfers into four earlier and nine current donors comes from the Python cross-check. |
| How many cells witness the endpoint bounds? | Identified the four extreme cells among the 7,202 nonzero cells. |
| Where does the order balance hold? | Corrected the Williams design description. Each distinct ordered pair appears once across the six rounds, counting only neighbours within a round. |
| What do the measurements support? | Distinguished compile memory from replay memory, added ranges for the paired control gaps and specified that the M2 reproduced the audit from saved M5 timings. |

## Reproduction record

* The [frontier verifier](verify_1296.py) passed 274 named axiom checks. It cross-checked 1,023 complete snapshots, 13 opening transfers, both lists of phases for each spelling, nine survey fields per row and all 781 prefix lengths. The [control verifier](verify_octa.py) passed 1,118 named axiom checks. The name sets can overlap.
* A separate M5 build started with an empty study cache and built `Frontier1296.Extensions`, `Frontier1296.Comparisons`, `Frontier1296.Spacing`, `Frontier1296.Threshold` and `Octa`. An isolated M2 tree with cached dependencies rebuilt the cumulative schedule, coverage and verification modules. It reran the two shortest new entrances at 139,136,696 and 192,094,136 moves.
* Fresh kernel replays passed for `Frontier1296.Comparisons` and `Octa` with their imports. Together they cover 85 new Lean modules. Another 50 passed kernel replay against built imports, including all 31 prefix modules and the cumulative proof. The three remaining new Lean files export data and ran during verification. The [workflow](../../.github/workflows/check.yml) requests a single `--fresh` replay of `Frontier1296.Verified` and its entire history. That cumulative fresh run remains pending.
* All 36 timed compilations and separate replays passed. The [additional proof check](verify_spacing.py) linked each of the five timed sources to the same blank walk, with only `propext`, `Classical.choice` and `Quot.sound` reported. The timing audit rejected 30 malformed variants.
* The [ledger](progress.py) and [tracker](tracker.py) reproduced byte for byte in the isolated tree. An independent build of the tracker matched the HTML and CSV exports. Browser checks covered 14 filters, 461 phase choices, 243 rule details and 1,636 linked trace comparisons. The tracker checks also rejected 19 malformed variants.
