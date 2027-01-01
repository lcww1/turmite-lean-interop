# A first million moves towards the period-264 entrance

[Lean checkpoint](LossPilot.lean) · [Conditional result](LOSS260.md) · [Verification](verify_loss_pilot.py)

Starting north on the blank lattice, `LLLRLRLRLLRRLLRL` reaches (−14,−24) facing north, on phase 0, after **1,048,576 moves**. Lean certifies the entire tape and that every earlier departure was inside [−96,64) × [−64,80). The saved tape has 14,431 nonzero cells by independent decoding. This count is a numerical cross-check.

The proposed entrance is at 42,917,485. [The bridge](LossPilot.lean) rewrites the entrance obligation as a further **41,868,909** steps from this checkpoint. That continuation may leave the storage frame. The conditional 260-loss argument on this walk also needs the exterior assumptions in [Lost260](Lost260.lean). The checkpoint alone does not discharge them. This spelling is separate from the period-260 study and from the 866 scheduled frontier prefixes.

## Cost of the pilot

[64 linked blocks](LossPilot/Joined.lean) each comprise sixteen kernel checks of 1,024 moves. Equal packed tiles share a declaration within a module. Each block imports the same [interface boards](LossPilot/Ends.lean). The pilot used about 4.6 MiB of Lean source. On the M2, the first block with the interface took 12.5 seconds. The remaining build took 778.5 seconds, and replay of the 66 component modules took 945 seconds. The root theorem was replayed separately. These are elapsed times under concurrent research load with library imports available.

An independent checker reads all the tries from the Lean source, runs the literal rule on a flat byte board and compares every pose and complete board at all 1,024 checkpoints. A visit that wraps to phase zero still counts as a departure. For longer runs, retain the checkpoint and divide the interface declarations into smaller batches before scaling the replay.

Run `python3 -B verify_loss_pilot.py --input --replay` here to regenerate every proposal, check all 64 block statements and the bridge for axioms, compare the full sequence and replay against built imports.

```lean
import LossPilot
open AtlasFrontier.LastFailure.Lost260.Pilot
#check reached
#check future
#check entrance
#print axioms pose
```
