# Sources and attribution

TurmiteLean Interop is an MIT-licensed library by Liam Welsh (lcww1), developed with OpenAI Codex. See LICENSE.

The literal rule, pose, tape and geometric estimates are adapted from Liam Welsh's [TurmiteLean](https://github.com/lcww1/turmite-lean/tree/e4e33e570cc340b361f04c3693ec2bc095675ee0/studies), in particular the coverage word walker and the short-powers Memory files, under the same MIT terms. The standard build includes only the relevant definitions and lemmas.

The finite machine, direction and control definitions, coordinate identities and speed proof are adapted from Oliver Boersma's [Steady.lean](https://github.com/oliverboersma/langtons-ant-4x4/blob/5596abe20bf15174450d7d2b05ef32931a3fd680/lean/Steady.lean). Copyright (c) 2026 oliverboersma. Retain the [MIT notice](docs/Boersma-MIT.txt) with copies. This port splits the file, uses Lean modules, scopes the declarations under TurmiteInterop.Steady and omits unrelated examples. Boersma credits Claude for assistance. The speed theorem and record argument are due to [T. S. McNamara](https://github.com/timClicks/turmite-autoresearch/blob/de818dd1d193580089bdfe5ceeb354ad03c3d71e/experiments/active/2026-12-record-speed/PROOF.md).

This project contributes the fixed-period argument, conversions, comparison proofs, tests, documentation and packaging. Codex generated the new code, proof scripts and documentation under Welsh's direction. Attribution to prior work does not imply endorsement or independent review. No priority claim is made.

The optional original-source build checks 32 exact files against scripts/upstream.csv. It uses both original sets of declarations in place of the scoped models. Its proof statements and bodies come from the same library sources.
