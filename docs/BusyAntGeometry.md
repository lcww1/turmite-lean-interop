# When can an ant enter the 104-step highway?

At a fixed lag and drift, a **last departure** is a move away from a site the
ant never reads again. For a realised binary highway, exactly those moves can
immediately precede a positive observation onset if arbitrary finite starting
paint is allowed. On the ordinary 104-step cycle, that gives **22 possible
entry phases**. The 112 starts in [Bartosz Naskręcki’s snapshot](https://github.com/nasqret/langton/blob/af5545061095d195a8733f2e0087eaacfc4a03dd/data/busy.json)
use eight of them.

**Credit, 2 January 2027.** Merlin, Liam Welsh’s ChatGPT assistant, supplied
the ideas, proof sketches and initial independent replay, including the
winding criterion, phase counts and 22 reverse constructions. Codex repeated
the calculations, formalised the results in Lean and extracted a small
canonical witness from tomarigi’s first record. The [importer](BusyAnt.md)
retains the original contributors and source rows. The [minimum-paint study](BusyAntMinima.md)
optimizes over entry phases. No priority claim is intended.

## What the clocks mean

Count completed moves. Compare departure `t` with `t+p`, using **incoming**
headings and the phase read before writing. A start is exact if the
observable translates at every clock from that start onwards and no earlier
start works. Let `Δ(t)` be the displacement between the positions and `h(t)`
the incoming unit vector. Then

```text
Δ(t−1) = Δ(t) + h(t) − h(t+p).
```

Two successive translated positions determine the next heading and two
successive headings determine the turn. Conversely, translating the pose
at one clock forces translation of the previous position. Thus an exact
positive position onset `s` forces exact pose onset `s+1`. In binary `RL` a
turn determines the phase, so observation starts there too. At `s=0` the
initial heading is free. Pose starts at zero if it agrees after `p` moves
and at one otherwise.

[Onset](../TurmiteInterop/Onset.lean) uses `Itinerary.moved_heading`,
`turn_inj` and [positional pullback](../TurmiteInterop/LeastTranslation.lean).
Its field argument adapts the commuting-action reasoning of
[Corner/Onset](../studies/atlas-cohort/Corner/Onset.lean) to arbitrary starts.
For each observable separately, advance by a multiple of one positive lag
past the other cut, apply the second translation, then cancel. Swapping
the roles proves the same exact onset for **every valid lag and its drift**.
This requires a valid tail for that observable. Equal turns can hide
different phases in a longer word.

For all 112 rows `T` is the source `steps`. At `T−1` the positions translate,
the headings are opposite and the colours differ. Hence `Δ(T−2)` differs
from the drift by twice the earlier incoming vector. The onsets are `T−1`
for position and `T` for pose and observation. Record 1 has shift `(2,2)`
and anchor 46,181. The [six reader checks](../scripts/test_busy.py) use
these ordered pairs.

| Clock | Earlier observation | 104 moves later | Boundary |
|---:|---|---|---|
| 46,179 | (−20,31,1,0) | (−18,31,1,1) | Position fails |
| 46,180 | (−20,30,2,1) | (−18,32,0,0) | Position starts |
| 46,181 | (−19,30,1,1) | (−17,32,1,1) | Pose and observation start |

## Least lag from signed turns

Measure a **pose** block. If only position is certified, advance the cut
one move. Give R weight +1 and L weight −1. Return to the same heading
makes the sum divisible by four. Call its signed quotient `W`.
[Plan.multiples](../TurmiteInterop/PathSpectrum.lean) gives `p = qd` and
`v = du` for least positional lag `q`. Pull its pose repetition back to
the same cut. The `d` equal turn blocks give `W = d Wq`, so

```text
gcd(p, |vx|, |vy|, |W|) = 1  implies  p is least.
```

[Winding](../TurmiteInterop/Winding.lean) requires a valid literal word
state, positive lag and nonzero total drift. Either coordinate may vanish.
A larger gcd is inconclusive. With finite paint the [Bridge](../TurmiteInterop/Bridge.lean)
transfers minimality to the observed machine. In `RL` a right turn adds
one black cell and a left removes one. All 112 blocks have 58 R and 46 L,
so gain 12 and `W=3`. Both component magnitudes are 2. The only possible
proper multiplier from drift, 2, cannot divide 3. The lag-52 comparison
in `checkLeast` is an independent cross-check.

## Why precisely the last departures?

The [general theorem](LastDeparture.md) counts the possible preceding
observations for any future, including walks that never become periodic.

At positive observation onset `T`, the preceding positions translate.
Equal preceding phases would give equal turns and, by undoing the common
turn, equal incoming headings. This would extend observation one move
earlier. Unequal phases remain unequal after cyclic increment. Their first
paired reread would contradict observation agreement. So the earlier site
is never read again.

Conversely, cut a realised observation tail at a last departure. Choose a
different valid phase there and undo its turn from the required outgoing
heading. From the next move the pose and all subsequent reads agree with
the reference. The affected tape cell is never needed again. The changed
read prevents entry one step earlier. Reverse `k` steps by moving back
along the incoming heading, decrementing the phase modulo the word length
and undoing the recovered turn. Each step changes at most one mark.

[LastDeparture](../TurmiteInterop/LastDeparture.lean) proves both inverses,
finite support and `realizable_iff` using [Agree.walk](../TurmiteInterop/GuardedTransfer.lean).
The continuation fixes positions, headings and reads strictly after the
change, in the original frame. An alternative phase is necessary.
A same-turn alternative preserves the pose at the change. An opposite
turn forces opposite incoming headings and gives exact position onset
`k` and pose and observation onset `k+1`. Binary RL always takes this case.

## The canonical cycle

Use zero-based phases of the least cyclic rotation with L before R.
[Tests/BusyAnt.lean](../Tests/BusyAnt.lean) contains the literal word.
Facing north at the origin its drift is `(2,−2)`. For departure `j`,
[DepartureRays](../TurmiteInterop/DepartureRays.lean) excludes exactly the
returns `P_i + n v = P_j` with `n ≥ 0` and `i + 104n > j`. A nonzero drift
component determines the candidate copy. Both coordinates must match.

| Calculation | Zero-based phases |
|---|---|
| Last departures | 7, 18, 25–29, 32–39, 55, 60, 63–65, 69, 70 |
| Possible positive observation entries | 8, 19, 26–30, 33–40, 56, 61, 64–66, 70, 71 |
| Observed entries (counts) | 33 (1), 35 (29), 36 (13), 38 (8), 39 (13), 40 (40), 64 (2), 65 (6) |

**Kernel checked.** Take record 1 at `T+64`, centre the head, rotate to
north and keep only black cells on future departure rays. This gives
22 painted cells. Lean starts from that explicit list. It checks the
actual 104 moves, primitive word, drift, [forward-ray reset](../TurmiteInterop/RayReset.lean),
infinite observation repetition and least lag. `classification` and
`realise` prove the entry list for this continuation at every positive
clock, with unrestricted finite paint. The list is indexed by the
preceding departure `j`, so entry has phase `(j+1) mod 104`.

**Computational evidence.** The [independent replay](../scripts/busy_geometry.py)
uses unit vectors and dot products on the full board symmetric difference.
It checks 108,215,107 moves through the verification blocks. Separately,
for each last `j` it takes the **full** record 1 tape at `T + ((j−40) mod 104)`,
toggles the cell, reverses the heading and undoes 100 steps. The 22 seeds
have 2,364–2,402 black cells. The unmodified reader checks 66 infinite
claims at clocks 100 or 101 and 66 ordered counterexamples one move earlier,
all with shift `(2,2)`, anchor 101 and replay through 205. As negative
controls the same alteration at all 82 revisited phases produces actual
counterexamples to observation from 101. Phase 4 first fails at 112.

**Scope.** The derivation of the 22-cell list from record 1, the long
prefixes of the 112 starts and the 22 specific large generated seeds
remain external computations. For each of the 112 rows, Lean checks the
supplied finite position block. The inference of minimality still requires
actual translation. For the standard cycle, the [minimum-paint proof](BusyAntMinima.md)
establishes the optima for exact observation onsets zero and one.
Classification of other highways remains outside its scope.

## Reproduce

From the repository root, use the [pinned download](BusyAnt.md#try-a-start)
and a fresh output directory. The importer enforces the input digest
`63b0cf0898eab24f9c9d3ce951e12ee896f1e2643228600314037b40e8cd9939`.

```sh
python3 -B scripts/verify.py --fresh
BUSY_JSON=busy.json python3 -B scripts/test_busy.py -v
python3 -B scripts/busy_geometry.py busy.json geometry
lake env lean geometry/CheckBlocks.lean
```

The last command checks 112 instances of `Itinerary.checkLeast` with
kernel reduction. `blocks.json` stores record number, clock, drift, phase,
three ordered pairs and the chronological block hash. `constructions.json`
stores departure phase, entry phase, population, seed hash and one row
per observable with onset, positive and negative certificate hashes and
the failing pair. Hashes use SHA-256 of compact JSON plus LF, in the
generator’s field order. The script checks both aggregate hashes. These
files are separate from draft-2 reports and the 29-case distribution.
