# TurmiteLean Interop

[![Verify](https://github.com/lcww1/turmite-lean-interop/actions/workflows/check.yml/badge.svg)](https://github.com/lcww1/turmite-lean-interop/actions/workflows/check.yml)
[Lean 4.37.1](lean-toolchain) · [MIT](LICENSE) · [Cite](CITATION.cff) · [Verification guide](docs/Verification.md)

Suppose you have proved that an ant's positions eventually repeat every 104 moves, shifted by a known nonzero vector. Can another researcher use that proof for a model that also requires the heading and the colour read to repeat?

**Yes, with the same lag and displacement**, for a valid cyclic L/R word ant on a finitely painted square grid. The richer trace may start repeating later. The library also proves that the two models agree on the least positive translating period. These are conditional results. The number 104 is only an example.

The package has no Mathlib or other Lake dependencies. It uses scoped versions of the [TurmiteLean and Steady models](NOTICE.md). If you work directly with the original Lean 4.36 declarations, use the [original-source build](docs/Verification.md#original-source-build).

[Choose a theorem and try both downstream examples](docs/Reuse.md) · [Migration from the combined research tree](docs/Reuse.md#migrating-from-the-combined-research-tree)

## Research on positional and observational highways

[**Which positional highways determine their observations?**](studies/primitive-highways/Note.md) · [LLR proofs](studies/primitive-highways/) · [General theorem](TurmiteInterop/Classification.lean) · [Reuse guide](docs/Classification.md)

For any realized translating path of a cyclic word ant, either all compatible tapes share the least observed lag, or the same path admits every positive multiple of its positional lag and even a tape with no observational highway. The primitive rule `LLR` illustrates the second case. Larger least lags and loss of periodicity require infinite paint. The [Atlas study](studies/primitive-highways/survey/) finds flexibility for 1,760 of 1,793 trace keys cited by primitive spellings in this collection. Browse [all 4,880 results](studies/primitive-highways/survey/results.csv) and the [review and attribution record](studies/primitive-highways/REVIEW.md).

[**One ant path, every multiple of 18**](studies/diagonal-highways/) · [Read the PDF](studies/diagonal-highways/Highways.pdf) · [Review the Lean proofs](studies/diagonal-highways/proofs/PowerTransfer/Coding.lean)

For `LLRLLR`, one marked square can delay repetition of the observed colours arbitrarily while the path stays fixed. With infinitely many marks on one diagonal, the same path can have any positive multiple of 18 as its least observed lag, or no observed highway at all. The [study](studies/diagonal-highways/) uses the released library and shows exactly where finite initial paint matters.

## New in v0.2.0

[Visit counts](docs/VisitCount.md) group departures modulo the **full displacement**. [Least translation](docs/LeastTranslation.md) checks a proposed positional period. The [onset examples](studies/onsets/) prove that the first repeating positions, poses, reads and rectangular certificates can occur at different times.

The main import provides the bridge, speed theorem, classification and visit counts. Import [replay modules](docs/Guide.md) individually when needed. The separate [turmite-atlas-proofs](https://github.com/lcww1/turmite-atlas-proofs) project holds bulk certificates, benchmark data and long blank walks. Neither a consumer nor the onset study needs that checkout.

## Import from another project

Use `leanprover/lean4:v4.37.1` in `lean-toolchain`. Add this block to your `lakefile.toml` and run `lake update TurmiteLeanInterop`.

```toml
[[require]]
name = "TurmiteLeanInterop"
git = "https://github.com/lcww1/turmite-lean-interop.git"
rev = "v0.2.0"
```

Save the following as `Check.lean` and run `lake lean Check.lean`. The proof uses your positional theorem `h` as its only dynamical input.

```lean
import TurmiteInterop

open TurmiteInterop

def rl : Word := ⟨[.right, .left], by decide⟩

example {p : Nat} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0))
    (h : ∃ N, Translates rl blank N p v) :
    Observed (machine rl 1) (encode blank 1) p (point v) :=
  (fixed_period_iff rfl (valid_blank rl) paint_blank hp hv).mp h
```

The `1` in `machine rl 1` means the alphabet has **two** phases. In general, supply `n` such that the word length is `n + 1`. To transfer a proof in reverse, use `.mpr`. The [tested downstream example](examples/Client.lean) shows how to specify a painted start and transfer a least-period proof back.

## Formal statements

All names below are in `TurmiteInterop`. The [standalone statements](Challenge.lean) and [proof entry point](Solution.lean) expose six targets for independent comparison.

| Theorem | What it preserves or yields |
| --- | --- |
| [`run_eq`](TurmiteInterop/Bridge.lean) | At each physical time, the encoded walk agrees with the machine on position, incoming direction and the **entire** tape. The initial tape may have infinite support. |
| [`run_decode`](TurmiteInterop/Bridge.lean) | Starting with any configuration of the corresponding four-heading machine, decoding after a run agrees with walking from the decoded start. |
| [`fixed_period_iff`](TurmiteInterop/Bridge.lean) | For each positive lag and nonzero vector, eventual positional translation is equivalent to eventual translation of the observed trace with the identical lag and vector. |
| [`least_period_iff`](TurmiteInterop/Bridge.lean) | A specified lag is least among all positive lags admitting some nonzero drift on one side exactly when it is least on the other. |
| [`highway_iff`](TurmiteInterop/Bridge.lean) | A positional highway exists exactly when a machine highway exists. |
| [`sublinear_of_no_highway`](TurmiteInterop/Speed.lean) | With no positional highway, for each natural C, eventually C times either absolute coordinate is at most elapsed time. This transports the McNamara–Boersma result. |

The length must match the encoded alphabet, and word-side runs require in-range phases. The last four statements assume valid phases and finite initial paint. The comparison concerns a cyclic word ant with one head, unit steps and a zero background. It makes no assertion that an arbitrary finite-state machine comes from a word, that the whole trail translates, or that a particular rule reaches a highway.

See the [API and proof guide](docs/Guide.md) for the coordinate convention, precise hypotheses, proof of lag preservation, smaller imports and use with existing machine-side results.

## Verify

With elan and the pinned toolchain installed, a normal build needs only Lake.

```sh
git clone --depth 1 --branch v0.2.0 https://github.com/lcww1/turmite-lean-interop.git
cd turmite-lean-interop
lake build
python3 scripts/verify.py
```

The build includes [regression proofs](Tests.lean). The Python check adds isolated specification elaboration, axiom checks, kernel replay and a new downstream project. **Only** `Challenge.lean` contains six deliberate `by sorry` placeholders. It is excluded from the default build and the import chain of every proof. Its warnings are expected during the isolated check. Import `TurmiteInterop` for the proved results.

The [verification guide](docs/Verification.md) covers clean Linux Comparator runs, the separate Lean 4.36 build and the optional Palomar preflight. A preflight is advisory. No registry status or independent human review is claimed.

## Cite and contribute

Liam Welsh. *TurmiteLean Interop*, [version 0.2.0](https://github.com/lcww1/turmite-lean-interop/tree/v0.2.0), 2026. [CITATION.cff](CITATION.cff) · [BibTeX](CITATION.bib)

Include the declaration name and resolved commit from your Lake manifest in reproducible work. Please credit the [underlying sources](NOTICE.md) for any results you use. OpenAI Codex developed the comparison and packaging under Welsh's direction.

Before starting a new formalization, check the [API guide](docs/Guide.md) and [open issues](https://github.com/lcww1/turmite-lean-interop/issues). An issue naming your intended theorem, upstream declaration and assumptions helps others avoid duplicating the work. Contributions should include a small client proof, keep the import graph free of placeholders, and run the checks above. For changes to a comparison target, update the isolated statement, metadata and Comparator configuration together.
