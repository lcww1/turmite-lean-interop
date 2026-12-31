# Checking the interval between losses

[Short note](RESULTS-SWITCH48.md) · [Proof guide](SWITCH48.md) · [Interval theorem](../../docs/CornerInterval.md) · [Reproduction](../../docs/Verification.md#frontiers-over-intervals-and-the-348-path-study)

## Credit and question

The [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) supplies the candidates. Keep the [record-level credits](../primitive-highways/survey/README.md#attribution) for the Langton’s Ant Project, Tim McNamara and the other contributors. The [project notice](../../NOTICE.md) describes Atharva Jillhewar’s visit classes and McNamara’s work on ranks, footprints and translated cyclers. See also [McNamara’s implementation](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py).

We take the predicted highway as a starting point and study all positions reached before its proposed onset. We give reusable Lean proofs for the intervening frontiers and for the lifetime of a site. This study makes no priority claim for the highway, the partial-order argument or the translated rectangle test.

## What needed checking?

* **What survives?** The [previous forecast](REVIEW-SWITCH40.md#independent-checks-and-limits) predicted a long interval without further losses *among the checkpoint sites*. Inside it we found eight other losses. Each one replaces a later entrant. Two more sites enter without displacing anyone. The [proof](Sweep48/Gap.lean) identifies the actual sites, checks that the four lists are disjoint and excludes changes at all other intervening times.
* **Which clocks count?** Both bounding losses are excluded from the ten changes. For a change on move $t$ compare the frontiers through $t-1$ and through $t$. The final 48 southeast steps run from the state at 52,330,091 to the state at 52,330,139. The eighteenth loss is on the next move. A rank counts departures strictly before the clock. It can increase while the position remains extreme.
* **Can an earlier visit be invisible?** Yes. The interval proof uses distinct tests for presence at the start and coverage at the end. The reduction to visible support includes the initial position and the current head and uses the hypothesis that both turn directions occur. A zero phase alone gives no proof of a first visit.
* **Does the earlier pattern repeat?** Only specific comparisons are certified. The loss multiplicities agree within each corner in increasing order of $x$. A separate [matching proof](Sweep48/Compare.lean) translates all the displaced sites on each paired landing. The shifts vary and three witness delays change.
* **How far does the conclusion extend?** The two exact lifetimes hold for every natural time. The complete event count concerns just the stated open interval. In particular, the final consecutive pairs fall outside it. The proposed marked-rectangle switch still depends on [reaching an acceptable terminal input](SwitchGuard/Narrow.lean). Matching the specified full tape is sufficient. The probe only needs the pose and selected earlier tiles, together with the guard proved by the replay.

## Cross-checks

An independent [Python simulation](verify_switch48.py) counts every departure from blank through the final landing. At 50,331,648 it finds 1,029,654 departure sites and 1,009,948 nonzero cells. At 52,332,729 the counts are 1,033,695 and 1,013,302. The simulation also checks the 31 first losses, 16 companions, ten internal changes and the two further pairs. The population counts are numerical. At the final landing of 52,337,059 the board has recorded the first 52,337,059 departures. The current head is included in the reached set.

The [independent event scan](forecast_switch.py) predicts 32 first losses at distinct times for the checkpoint at 58,720,256. One of them, at 58,732,216, displaces a site away from the departing head. The forecast ends this group at 58,750,130. These are targets for verification.

The Golly bridge covers the seven-letter [gain control](GAIN-SIXTY-FOUR.md). Its validated range excludes this fifteen-letter rule. Endpoint agreement is evidence about the tape and pose. It leaves visit history to the replay proof.

Claude Code reviewed the interval argument and the event counts. Its questions prompted explicit checks on which sites were displaced, rank conventions and the boundaries of the 48-step trace. The agy review highlighted a possible double count at 52,330,093. That landing is already one of the eight replacements. Its concern that ranks had decreased arose from comparing counts at different sites. Only one departure occurs per step. The two entries of each pair count the past departures at the two displaced sites separately. These reviews were checks of the written argument. The [Lean proof](Sweep48.lean) and simulation settle the indexing.

## Replaying the proofs

The Lean build and a second kernel pass covered all **571** new modules, 409 in `Switch48` and 162 in `Sweep48`. These passes used built imports. Checks of 125 named declarations found only the standard Lean axioms or no axioms. Regenerating 395 and 127 source modules respectively gave byte-for-byte matches. The [small interval client](../../Tests/CornerInterval.lean) and the [table differences](Sweep48/Changes.lean) also passed fresh kernel replay in an isolated copy. The latter checks the differences of the proposed lists. The long replay establishes that the lists describe the actual walk.

Some frontier reductions used several GiB of memory. After interrupted attempts we checked the largest modules one per process, using one Lean thread and immediate allocator purging. The [verifier](verify_switch48.py) now gives those four modules their own processes. For the costlier fresh check of all historical imports follow the [proof guide](SWITCH48.md#reproduction).
