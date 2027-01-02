# How much paint does the standard highway need?

Eleven black squares suffice for the ordinary Langton ant to follow its
104-step highway immediately. If the full observations must begin
repeating **exactly one move later**, the minimum rises to thirteen.

| Exact observation onset | Fewest initial black cells | All optimal entry phases | Witness drift |
|---|---:|---|---|
| 0 | 11 | 44 and 77 | (2,−2) and (2,2) respectively |
| 1 | 13 | 39 | (2,2) |

These are phases of the first repeating observation, numbered from zero
in the [least rotation of the turn word](../Tests/BusyAnt.lean). The
initial position and heading are free. We use RL, with a right turn on
white and a left turn on black. Each departure flips its square.

The result fixes **which highway** and **when it starts**. With no deadline
the blank start itself reaches this highway. We make no claim about other
104-step cycles or the uniqueness of boards at an optimal phase.

## The Lean statements

[BusyAntMinima.lean](../Tests/BusyAntMinima.lean) defines `Standard s T j`
on an actual valid walk. For some nonzero displacement, positions, incoming
headings and reads translate at lag 104 from T forever, with no earlier
start. Its first repeating block spells rotation j. The arbitrary initial
board is counted by a duplicate-free list of **all and only** its nonzero
cells. No bound on the coordinates is assumed.

`Attains T j k` asks for such a start with exactly k black cells.
`MinimumPaint T k` requires both a witness at some phase and a lower bound
for every phase and board. These four results have no geometric hypotheses.

```lean
import Tests.BusyAntMinima
open TurmiteInterop.Tests.BusyAnt

example : MinimumPaint 0 11 := minimum_zero
example : MinimumPaint 1 13 := minimum_one
example (j : Nat) : Attains 0 j 11 ↔ j = 44 ∨ j = 77 := optimal_zero j
example (j : Nat) : Attains 1 j 13 ↔ j = 39 := optimal_one j
```

## Why waiting one move costs more

1. **Locate each read.** At the cut, put the reference head at the origin
   facing north. Rotate north to the actual heading and translate the origin
   to the actual head. [The geometry proof](../Tests/BusyAntGeometry.lean)
   shows that this placement is injective and commutes with turns and moves.
   Induction on the observed word gives the actual reads in this frame.
2. **Charge first contacts.** A left turn on a square's first visit requires
   an initially black square. [FirstReads.forced](../Tests/BusyAntFirstReads.lean)
   removes that square from the available paint and records every visited
   site to avoid charging it twice. Kernel reduction checks the 104 rotations.
   A single block already forces eleven cells. Only phases 44 and 77 can
   attain that bound.
3. **Recover the previous move.** For onset one, the previous square is
   (0,−1) in the entry frame. By the [last-departure theorem](LastDeparture.md)
   it cannot occur again. In every phase outside the
   [22 eligible entries](BusyAntGeometry.md#the-canonical-cycle), two copies
   of the observed block contain that square. The second copy matters.
   For example, phase 5 first returns at offset 115 from the cut.
4. **Count again with the predecessor.** The read just before entry must
   differ from the one 104 moves later, so it is the opposite binary colour.
   Prepend that event and count first contacts from the actual initial clock.
   The two cheapest immediate phases have been excluded. The resulting
   bound is thirteen, and equality forces phase 39.
5. **Prove attainment.** [The three explicit boards](../Tests/BusyAntSeeds.lean)
   have the stated cardinalities and turn blocks. At the cut the translated
   head agrees after 104 moves, and a [ray reset](../TurmiteInterop/RayReset.lean)
   checks every site the continuation may read. This proves translation
   forever. For phase 39 a failed read comparison at time zero rules out
   immediate onset.

## Try a witness

Start at (0,0) facing north with exactly these black cells for phase 44.
Positive y is north.

```text
(-2,-2) (-2,-1) (-1,0) (0,1) (1,-2) (1,1)
(2,-2)  (2,0)   (3,-1) (3,0) (4,0)
```

From the repository root, run `lake build Tests.BusyAntMinima` for the
study or `python3 -B scripts/verify.py --fresh` for the full audit.
The Lean proof needs no BusyAnt snapshot or external enumeration.

## Context and credit

Merlin, Liam Welsh's ChatGPT assistant, supplied the original last-departure
argument. Codex developed the minimum-paint calculations and Lean proofs
under Liam Welsh's direction. Claude Code and agy provided independent
mathematical suggestions during the review.

[Hao Ke's four-cell port](https://www.kehao.me/papers/langtons-ant-four-cell-port/)
allows a transient before the highway. [Tim McNamara's exact footprint](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659)
describes how to construct initial colours for a specified repeating path.
Here the optimization ranges over phases at two prescribed observation
clocks. See the [source notes](../NOTICE.md) for the models and related work.
