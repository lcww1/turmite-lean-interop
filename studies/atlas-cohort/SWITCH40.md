# From the joint loss to the 31-site census

[Short note](RESULTS-SWITCH40.md) · [Checkpoint proof](Switch40.lean) · [Loss proof](Sweep40.lean) · [Ray test](../../docs/CornerRay.md) · [Table](losses40.csv)

## Exact statement from blank

The ant starts on the blank square grid at (0, 0), facing north. At each departure it reads the phase, turns according to the corresponding letter of `LLLRLLRRLLLLRRR`, increments the phase modulo 15 and moves one unit. Time *t* means *t* completed moves. Extremality refers to every site reached by time *t*, including the current head, in one of the four product orders.

Starting from [the last joint loss](SWITCH32.md), the next 7,477,478 moves reach **(156, −52) facing south at 41,943,040**. The complete frontier has the following distribution.

| Order | Original sites | Lost alone | Lost with a companion |
|---|---:|---:|---:|
| Northwest | 7 | 1 | 6 |
| Southwest | 3 | 0 | 3 |
| Southeast | 16 | 14 | 2 |
| Northeast | 5 | 0 | 5 |
| Total | 31 | 15 | 16 |

The 31 original sites are distinct even across orders. Every one has three departures. The [translation identities](Switch40/Checkpoint.lean) take the preceding census, remove its only rank-two site, and translate groups by 23 or 25 diagonal steps in their outward directions. They compare **two finite sets**. They do not assert a translating trajectory.

## Following a record

The [Lean table](Sweep40/Table.lean) gives each loss clock, source, destination and order. `Loss40.complete` is an equivalence for arbitrary coordinates and departure count. `Loss40.correct` supplies the following information for every listed record, whose landing time is *L*.

* The original site C is extreme in its order at every clock from the census up to *L* − 1 inclusive, and at no later clock. Its rank remains three until the landing. Its only visit during that interval is at *L* − 1.
* Write D for the landing. Rotate the vector D − C clockwise by a quarter turn to obtain *s*. Set A = D + *s*, B = C + *s*, E = A + *s*, F = A + (D − C). In the four clocks before *L* the ant visits E, A, B, C in order. The last three reads are 0, 3, 3.
* For each pair, `Evidence.fresh` shows that A was visited exactly once before *L*, at *L* − 3. This uses the departure count of an extreme. Zero ink alone would be inconclusive.
* For each single, the first site F on the ray from A had been reached at *L* − 6 (11 records) or *L* − 14 (four records). A recorded visit suffices. This does not claim it was the first or last such visit.
* `exact_losses` quantifies over **all orders and all sites** at these 31 landings. The [list of displaced cells](Sweep40/Census.lean) has length 47 with no duplicates. The [geometry](Sweep40/Local.lean) handles other possible sites and `Extreme.unique_order` excludes the three other orders. The [counterexample at move 5,886](Sweep40/Gap5886.lean) explains why checking F alone would be unsafe.
* `read_iff` independently ties A’s loss to a read of zero at E on these 31 occasions. Either outcome is consistent with the three subsequent reads. This is a statement about the listed records.

The first loss is at 44,048,792. The [sharp bound](Sweep40.lean) says that, for every *t* from the census onward, all original sites have lost their place in their respective orders **if and only if** *t* ≥ 44,072,756. At that last landing the head is at (−274, 608) facing north. Sites can continue to be visited after losing extremality.

## Why the approach is insufficient

`Loss40.contrast` pairs the first landing with a [northwest square from the fourth stage](Sweep40/Contrast.lean) of the earlier replay. In both squares the relative route is E → A → B → C → D and the four old phases are 0, 0, 3, 3. At 3,740,694 only C loses its place in the northwest order. At 44,048,792 both C and A do.

For the earlier square `Contrast.gap` excludes visits to every site (−172, y) with −18 ≤ y ≤ 35 before the landing. A bound on the earlier history through 3,739,648 and a 1,046-departure test cover the entire interval. `Contrast.blocker` locates the ant at (−172, 36) on move 3,740,316. This is the nearest blocker on the open ray from A = (−172, −19).

The stronger comparison uses **459,604 and 3,740,694**. The earlier event comes from the stored state at 458,752. `Contrast.double` and `Contrast.single` classify every loss in this order, and `Contrast.square_pair` and `Contrast.square` certify the same reads and route. The state windows in `Contrast.identical` are taken **one move before** each landing. They include the incoming heading and the 81 current phases with offsets in [−4, 4] on both axes, centred on the head. `Contrast.same_ray` proves agreement for 54 additional queries of the full visited history.

`Contrast.no_window` rules out any predicate of exactly these data that would decide whether A loses its place on every such approach of this one blank walk. Its input omits time, absolute coordinates and the rest of the board. The proof uses two witnesses. It gives a lower bound on this observation scheme without claiming that larger windows fail, or that 55 queries suffice in general.

## What remains conditional

The eight checkpoint stages and two further stages join exactly, including their stored boards. The [chain](Sweep40/Chain.lean) reuses partial states to check nearby traces. The ant reaches 44,072,756 from blank. From there the proposed input at 61,587,456 still needs 17,514,700 moves. Given the connecting segment, `Loss40.candidate` gives the entrance at 62,357,192. The final 769,736 moves and the conditional northeast and southwest interruptions were checked [previously](SWITCH-GUARD.md). Losing a historical extreme is a different event from a translating rectangle meeting a mark.

## Reproduction

Use the pinned toolchain in this directory. The first two commands are independent of the long replay.

```sh
export LEAN_NUM_THREADS=2
lake build Sweep40.Gap5886
python3 -B ray_losses.py --output ray-losses.html
python3 -B verify_switch40.py --numerical
python3 -B forecast_switch.py
```

The full verifier regenerates 473 + 134 replay modules, builds the proofs and checks their axiom dependencies. With `--numerical` it also simulates independently in Python. With `--fresh` it requests a second kernel pass through the entire import closure, including earlier studies. For a second pass over the 640 new modules against their built imports use `--replay`. The script names components in batches of six and calls the [same checker function for the roots](ReplaySwitch40.lean). Naming a root directly in the command-line checker selects every module below it.

```lean
import Sweep40
open AtlasFrontier.SwitchGuard
#check Switch40.checkpoint
#check Loss40.complete
#check Loss40.correct
#check Loss40.exact_losses
#check Loss40.Evidence.fresh
#check Loss40.read_iff
#check Loss40.contrast
#check Contrast.gap
#check Contrast.blocker
#check Contrast.identical
#check Contrast.no_window
#check Loss40.sharp
#check Loss40.candidate
```
