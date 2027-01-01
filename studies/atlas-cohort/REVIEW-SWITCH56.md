# Checking the corner switch from blank

[Result](RESULTS-SWITCH56.md) · [Proof map](SWITCH56.md) · [Two adjacent rows](../../docs/CornerRow.md) · [Checks](../../docs/Verification.md#the-corner-switch-from-blank)

## What was known?

The [Turmite Highway Atlas record](https://github.com/lcww1/turmite-highway-atlas/blob/15f7d81f283ca891c1e75425e85c9b7016f65b80/rules/15/LLLRLLRRLLLLRRR.md) already supplies the literal period 124, drift (2, −2), and positional, pose and full-reading onsets. The volunteer Langton’s Ant Project records [rule 28,872](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28872&fields=895). The Atlas also identifies the earlier traversal for [rule 12,488](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12488&fields=895), allowing reflection and a change of starting step. Preserve the [individual credits](../primitive-highways/survey/README.md#attribution).

Tim McNamara’s translated rectangle criterion supplies the test used here. The [source notice](../../NOTICE.md) credits his work on footprints and ranks and Atharva Jillhewar’s phase grouping for the classical ant. The earlier [opposite-corner study](OPPOSITE.md) already proved the switch, its schedules and the contact table conditional on reaching the entrance. It also proved that a single fixed choice of corner would fail under that hypothesis. The [previous forecast](RESULTS-SWITCH48.md) anticipated the 32-site checkpoint.

The work here connects the blank orbit to that entrance, derives the exact earlier position boundary, counts the overlapping interruptions, and certifies a separate episode on the frontier of the reached set. The two-row argument is factored out as a library theorem. We make no claim of priority for the highway, the test or the elementary order argument.

## What did the checks test?

* **Empty cells.** The unbounded [independent replay](verify_switch56.py) keeps true visit counts in a dictionary, including sites whose symbol rolled back to zero. At 58,720,256 it finds 1,118,837 departure sites and 1,097,400 nonzero cells. It checks the four frontiers both ways, accounting for the current head. It also tests every first loss and the 92-sample comparison. It reaches 1,123,149 departure sites and 1,101,707 nonzero cells at 58,750,130.
* **One departure.** The rank is checked at the checkpoint. The first visit needs independent location in time. The proof recovers it from a checkpoint 17 moves earlier, then uses rank one to exclude a previous visit. A phase of one alone would allow 16 or more departures.
* **No gap in the replay.** The three segment lengths sum to 9,250,397, exactly the remaining distance in the preceding report. Both handoff and entrance populations are checked independently. They are 1,173,113 and 1,268,929 departure sites, with 1,151,328 and 1,247,019 nonzero cells respectively. Lean also verifies the equality to the full proposed handoff board, then uses the previously proved projection theorem.
* **Finite comparisons versus infinite claims.** Python compares 358 starts at seven lags with the first translated copy, giving 2,506 checks. It recovers the [twelve contact intervals](contacts56.csv), the 406 interrupted pairs and the two symbols on each overlapping start. Only the Lean schedule handles every positive lag, displacement, later start and translated copy.
* **Two different uses of corners.** A historical extreme can disappear when a new position dominates it. A rectangle can fail because a previously painted cell lies in the translated box. Neither the 77-move comparison nor the historical frontier alone predicts the highway or its interruptions. The [scan](forecast_switch.py) counts many other events on the prefix. Its aggregate extrema and distances remain numerical.
* **Independent review.** Claude Code and Gemini Antigravity (`agy`) reviewed the row argument and the interruption arithmetic in separate text prompts. Both emphasized the need for witnessed landings and the distinction between a failed test and one that has passed before. Two interrupted lags at a start do not exhaust all failing lags. A disagreeing diagonal corner need not be the only disagreeing cell. The reviews checked reasoning and wording. They did not audit the Lean implementation or replay the walk.

## Where to check next

The [bounded survey comparison](scan_interruptions.py) reads [762 recorded intervals](opposite-scan.csv) across 102 words. Only the period-124 example has both transverse corner types in this table. This observation depends on the survey selection and tested multipliers. There is no uniqueness claim over primitive ants.

For `LRLRRLRRLRRLRLL`, the existing [blank proof](ShortMillion/LRLRRLRRLRRLRLL.lean) supplies a shorter route to a new question. Multipliers 3 through 7 appear to be interrupted together on all 32 offsets from 3,016 through 3,047. This is an inexpensive test of what survives when several witnesses are needed. The largest concurrency in the numerical table is 25 for `LRLRLRRLLRRRL`, a much longer proposed blank prefix. Neither overlap count is a Lean conclusion here.
