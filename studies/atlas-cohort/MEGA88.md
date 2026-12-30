# The long control at 92,274,688 moves

[Continuation](Mega88/LLRRRRLRRLRLRLRR.lean) · [Guarded replay](Mega88/Guard.lean) · [Endpoint and bridge](Mega88.lean) · [Schedule](Control88.lean) · [Previous endpoint](MEGA80.md)

Lean verifies **92,274,688 moves from blank** for `LLRRRRLRRLRLRLRR`, adding 8,388,608 moves to the previous prefix.

## When the storage frame crosses the observation window

| Old storage frame | First outside position | Clock | Added side | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 576 × 544 | (−67, −265) | 85,387,438 | South | 174 + 850 |
| 576 × 560 | (264, 165) | 91,457,295 | East | 783 + 241 |

The first outside landing can finish a segment. The next departure requires the enlarged frame. These two enlargements create a new problem. The tile-aligned frame extends five rows south and two columns east of the [terminal write window](Mega56Handoff.lean). Knowing that the ant stayed inside the storage frame no longer suffices to reuse the terminal proof.

The reusable [`Guarded` checker](Mega88/Guard.lean) tests a second rectangle at every departure while retaining the original moving-tile interpreter. `Guarded.certify` gives both an ordinary replay segment and a proof that every departure lies inside that second rectangle. The two rectangles can have different origins. Neither needs to contain the other.

[`physical_bound`](Mega88.lean) uses frame inclusion through the first exit, then the extra checks for all 6,887,250 remaining moves. `Tests.reject_guard` demonstrates the distinction at (279, 0). An unguarded move succeeds there, a guarded move fails, and stopping without departing is allowed. The [schedule](Control88.lean) now uses the endpoint encoded in the terminal window.

## A unique minimum frame

The ant ends at **(−12, −26) facing north**, with **233,915 nonzero cells**. The independent numerical walk counts 250,179 distinct departure sites. The support spans [−309, 266] × [−266, 277]. The symbol 15 at (−70, −262) requires four bits.

Both dimensions are exact multiples of 16. The unique smallest logical rectangle and the unique smallest whole-tile rectangle therefore coincide. The [compact snapshot](Mega88/Compact.lean) uses 576 × 544 cells, saving 71 tiles against the inherited 592 × 560 frame.

## What remains

The [terminal certificate](Mega56Handoff.lean) verifies the last 8,203 moves to 102,375,435 from a supplied state at 102,367,232. **Connecting the verified prefix to that state still requires 10,092,544 moves**, exactly 616 blocks of 16,384. Classification from blank remains conditional. `bridge_iff` and `combined_bridge_iff` cancel 8,388,608 and 33,554,432 verified moves respectively, for every target snapshot and residual length.

Across the 866 scheduled rows there are 120,973,871 verified moves, with 1,675,203,230,742 remaining to the survey clocks. Only the saved prefix at index 238 changes.

## Reproduction

From `studies/atlas-cohort`, run the following commands.

```bash
LEAN_NUM_THREADS=2 python3 -B verify_mega88.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega88
LEAN_NUM_THREADS=2 python3 -B verify_control88.py
lake env lean --run Schedule88Export.lean
```

The [verifier](verify_mega88.py) regenerates the [continuation](generate_mega88.py), rejects 21 malformed plans and compares 8,256 snapshots at 8,253 clocks against a separate walk using unreduced visit counts. The 8,252 direct intervals form 514 blocks. All comparisons matched. We replayed all 518 component modules, the root proof and the schedule in the Lean kernel against built imports, checking the blocks in batches. The axiom audit covered 8,962 distinct declarations across the continuation, terminal check and schedule. Use `--fresh` on the verifier to replay the full dependency closure.
