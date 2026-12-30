# Changes

## v0.2.0

- Classify all compatible initial tapes on a realised translating path. The unrestricted dichotomy and the single-edit finite-paint result have different hypotheses.
- Count visits using residue classes modulo the full displacement. Check grouped minima and least translations.
- Retain the research branch’s `TurmiteInterop.ReplayCut` and provide `TurmiteInterop.Replay` for clients that need all replay modules. [Migration and examples](docs/Reuse.md).
- Add optional modules for segmented, sparse and moving-window replay, checkpoint reuse and translated intervals. Import each by name to keep the default consumer small.
- Include [four exact onset examples](studies/onsets/) in their own Lake project. Large generated Atlas certificates and benchmarks live in the separate `turmite-atlas-proofs` project.

The library still uses Lean 4.37.1 without Mathlib. The six original comparison targets are unchanged. Classification, the replay modules and the studies get separate Lean checks.

## v0.1.0

[Initial bridge and speed results](https://github.com/lcww1/turmite-lean-interop/tree/v0.1.0).
