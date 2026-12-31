# Checking the ray test

[Short note](RESULTS-SWITCH40.md) · [Landing proof](SWITCH40.md) · [General theorem](../../docs/CornerRay.md) · [Commands](../../docs/Verification.md#the-ray-test-and-the-331-path-study)

## Credit and scope

The [pinned Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) supplies the proposed trajectories. Retain the [record-level credits](../primitive-highways/survey/README.md#attribution) for the Langton’s Ant Project, Tim McNamara and other contributors. See the [previous scope note](REVIEW-SWITCH32.md) and [project notice](../../NOTICE.md) for Atharva Jillhewar’s visit classes, McNamara’s work on ranks and footprints and the use of his [translated-cycler test](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py).

Here we ask which sites lose extremality in the whole reached set. McNamara’s translated rectangles are used in the highway proofs. These are different questions. This round adds a Lean criterion for a second loss when a unit square has the specified three corners, a visible-support version, and a complete check at 31 selected clocks. It makes no priority claim for the geometry or the highways.

## What could go wrong?

* **The 31 clocks are selected.** They are all first losses of the checkpoint sites, with all simultaneous losses included. They are not all losses through the end of the sweep.
* **The four reads fail outside the list.** Lean proves the [two northwest examples](SWITCH40.md#why-the-approach-is-insufficient) have the same four reads and relative positions yet differ in the second loss. The second comparison at 459,604 and 3,740,694 rules out even the 9 × 9 phases, the heading and 54 additional history queries along the ray. This leaves larger neighbourhoods open. The hypotheses fix the four reads. The proof does not give the predictor a clock or absolute coordinates. We never infer that the earlier visit count is zero from a zero phase.
* **A local search can miss a blocker.** Claude Code’s review flagged this failure mode. The agy review checked the elementary northwest argument, including the strict inequality on the ray. Neither review is a proof. Lean checks the geometry and the [blank counterexample](Sweep40/Gap5886.lean) independently.
* **A visible blocker need not be the historical site first found.** The [snapshot theorem](../../TurmiteInterop/VisibleRay.lean) proves the existence of some visible blocker. Include both endpoints. Retain the premise that the word uses both turn directions.
* **Disjoint coordinates matter.** The 47 count uses a checked duplicate-free list, including the 16 companions. The earlier [32-site study](SWITCH32.md) has two original sites lost on a single move. This time the extra sites are recent additions.

## Independent checks and limits

An unbounded Python simulation counts every departure from blank through 44,072,756. At 41,943,040 it finds 976,543 departure sites and 958,703 nonzero cells. At the final landing it finds 980,629 departure sites and 962,278 nonzero cells. The fresh landing itself has not yet had a departure. Python also checks the phases and four reads at both matching windows. These population totals are numerical. Lean checks the states, four complete frontiers, loss histories, short traces and sharp endpoint.

The build and the separate kernel replay covered **all 640 new modules** in `Switch40` and `Sweep40`, using their compiled imports. The 103 declaration checks found only the standard Lean axioms or no axioms. The small library tests and the 5,886 example also passed fresh kernel replay. The long run reused older checked imports. The [reproduction commands](SWITCH40.md#reproduction) distinguish the two modes.

The [separate event scan](forecast_switch.py) matches the previous two frontiers and this table. At 50,331,648 it predicts the same pattern of pairs and singles within each order after sorting by x. Between landings 17 and 18 it predicts a gap of 1,977,998 moves. That comparison is a proposal for the next round.

The Golly bridge covers the seven-letter [gain control](GAIN-FIFTY-SIX.md). Its supported range does not include this fifteen-letter rule. Golly endpoint agreement is independent evidence about the board and pose. It does not certify every earlier visit.

The [previous hosted run](https://github.com/lcww1/turmite-lean-interop/actions/runs/52958322717) lost a short-path runner after about 144 minutes with a shutdown signal. A long job can therefore end before reaching later verifiers. The separate hosted ray job puts the small counterexample, the finite checker and the independent scan near the start. For a full audit, use the local commands linked above. A green small job alone does not certify the long walk.
