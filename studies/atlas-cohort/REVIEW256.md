# Review of the 171 cases and tiled replay

29 December 2026 · [Frontier report](FRONTIER256.md) · [Benchmark](SPARSE.md) · [Proof status](PROGRESS.md)

## Independent recomputation

A separate Codex agent read the pinned Atlas cases and reconstructed their period walks from the supplied packed starts. Across 684 checkpoint intervals it checked 38,692 departures, the flag closure, signed drift, least movement period, primitivity and compatible phase offset. It grouped visits using determinant and residue coordinates and also counted translated visits directly. All nine survey fields agreed. Its roster check found 174 frontier records in the interval and three earlier rigid results. This was a second calculation on the same sources. It did not establish blank entrance.

Different agents developed the sparse library and the adapter with benchmarks. The main verification used a separate C++ walk from blank for each new case. It compared the 171 tapes against the Lean exports, tested a changed required phase on every tape, and rechecked the two shortest cases locally. The formal proof obligations are described in the [frontier report](FRONTIER256.md#what-was-verified-from-blank).

## Claude Code critique

Two read-only reviews used Claude Code CLI with model identifier `claude-opus-5-5` and tools disabled. Each received selected source text and measurements. Neither reviewer ran Lean, the simulator or the benchmark. This was automated criticism, separate from kernel verification and external peer review.

The first pass examined the sparse definitions, Atlas bridge, example, generators, aggregate proofs and preliminary measurements. It identified the following points.

| Concern | Response |
| --- | --- |
| The 171 proofs used dense prefixes. Sparse execution had only been demonstrated on two older controls. | Kept the two results separate. Added [a formal conversion](../../TurmiteInterop/ReplayTile.lean) and [a theorem for all 297 prefixes](Frontier256/Checked.lean). No additional blank conclusion follows. |
| One timing per format, with dense always first, obscured process overhead. | Repeated three times, reversed order in the second trial and measured a trivial proof separately. Reported raw times because baseline subtraction gave negative values on the short walk. Clarified exactly which proofs were timed. |
| Catalogue completeness, uniqueness and prefix counts could be misread. | Separated the external roster test from Lean’s literal distinctness theorem and distinguished 317 conditional cases from 297 prefixes. |
| Fixed phase width and partial tiles needed explicit treatment. | The common prefix generator rejects words outside its supported alphabet and length. It retains four-bit digits to agree with the verified grid. The sparse proof explains why its digit lemma applies to all 256 slots. Both selectors exclude the pilot pair. |
| A numerical window can propose a bound without proving that earlier writes stayed inside. | The suffix bound, pose and reads remain explicit in [`Remaining`](Frontier/Resume.lean). |

The second pass examined the conversion, mixed example, combined prefix theorem and repeated benchmark. It found no substantive mathematical gap. It highlighted the alignment requirement, the open suffixes and how close one timing was to the baseline. The [guide](../../docs/SparseReplay.md) now illustrates which grids can be widened directly. The [benchmark](SPARSE.md) links the separate panel results and calls out the 0.002 second difference.

The final interpretation rests on the theorem statements and reproducible checks. Neither an automated reviewer nor the recorded simulation digests can establish an entrance hypothesis.
