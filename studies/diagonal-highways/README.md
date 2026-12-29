# One ant path, every multiple of 18

**Positional and observational highways for a repeated turn rule** · 29 December 2026

[Four-page paper](Highways.pdf) · [Main Lean theorems](proofs/PowerTransfer/Coding.lean) · [Related work](Related-work.md) · [Proof guide](proofs/README.md) · [BibTeX](CITATION.bib)

Start the ant at the origin facing north with the rule `LLRLLR`. On a blank board, its path repeats every 18 moves, shifted one square southwest, starting at move 38. How much can the colours it reads change if **every step stays the same**?

At site (2 − q, −1 − q), for each integer q ≥ 0, choose initial phase 0 or 3. Leave the rest of the grid blank. Since phases three apart prescribe identical turns, the ant follows the blank path exactly. An observer who records the full phase can still tell the two colours apart. An observational highway requires the translated positions, incoming headings and phases read before each turn to agree.

| Sites at phase 3 | Least positional lag | Least observational lag |
| --- | ---: | ---: |
| None | 18 | 18, starting at move 55 |
| Just index q | 18 | 18, starting at move 56 + 18q |
| Every m-th index, starting with zero, m ≥ 1 | 18 | 18m |
| Square indices 0, 1, 4, 9, … | 18 | None |

The last visit to site q occurs at time **55 + 18q**. For any positive integer d, the observations translate by (−d, −d) at lag 18d from a given time A ≥ 55 exactly when sites q and q + d have the same initial phase for all q whose last visit is at or after A. This also characterizes all eventual observational lags. The result holds for every literal power of `LLR` with at least two copies.

The infinite examples use information already present on the initial board. For finite paint, the library guarantees agreement of eventual translating periods. The single mark shows how far apart the first valid starting times can be.

## Review the arguments

The links below point to declarations in `PowerTransfer.Eighteen`. The Lean predicate `S : Nat → Prop` selects the marked indices.

| Paper | Lean |
| --- | --- |
| Theorem 1, all possible lags and drifts | [`diagonal_spectrum`](proofs/PowerTransfer/Coding.lean#L122) |
| Last visit lemma | [`hit` and `last_visit`](proofs/PowerTransfer/Onset.lean) |
| Theorem 2, exact criterion at a given time | [`diagonal_cut_iff`](proofs/PowerTransfer/Coding.lean#L86) |
| One mark, exact delay | [`single_mark`](proofs/PowerTransfer/Onset.lean) |
| Every positive multiple of 18 | [`every_multiple`](proofs/PowerTransfer/Coding.lean#L143) |
| Square indices | [`no_observation` and `finite_paint_essential`](proofs/PowerTransfer/Infinite.lean) |

For a counterexample stated in the public library types, see [`PowerTransfer.fails_without_finite_paint`](proofs/PowerTransfer.lean). The [proof guide](proofs/README.md) explains how the adapter uses the released library. [Related work](Related-work.md) compares the construction with earlier finite-exception results, including McNamara's exact read footprint.

## Verify from the repository root

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or newer.

```sh
cd studies/diagonal-highways/proofs
python3 -B scripts/verify.py --fresh
```

This is a separate Lake project. It fetches [TurmiteLean Interop v0.1.0](https://github.com/lcww1/turmite-lean-interop/tree/v0.1.0) at its locked commit and uses Lean 4.37.1. The root library does not depend on the study. The verifier checks [source provenance](proofs/SOURCES.md), builds the proofs, checks the [dependency and axiom report](proofs/evidence/audit.txt) and replays the import closure with `leanchecker`. With curl installed, add `--online` to compare the reconstructed sources with their pinned GitHub originals. The finite Golly observations are optional supporting evidence.

## Cite or contribute

Liam Welsh directed the study. OpenAI Codex developed the new arguments, formal proofs and exposition. This is a research note open for review. Please cite the [note](CITATION.bib) with the Git commit you used and name the relevant Lean declaration. The [library citation](../../CITATION.cff) is separate.

Corrections, prior references and proof improvements are welcome through [issues](https://github.com/lcww1/turmite-lean-interop/issues) or pull requests against `main`. For a paper edit, change [Highways.typ](Highways.typ) and include the rebuilt PDF. From this directory, run `typst compile Highways.typ Highways.pdf`. The paper uses Typst 0.15.1, Libertinus Serif, New Computer Modern Math, Arial and DejaVu Sans Mono. The two vector figures are included. Regenerate them with `python3 figures/draw.py` and ReportLab if needed.
