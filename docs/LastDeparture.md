# What does the future tell us about the last move?

A walker has a **head** giving its address and all internal control. An
**observation** is the head together with the symbol read at that address.
This pair determines the new head and the symbol written at the same site.
All other sites stay unchanged. Fix the entire sequence of observations
strictly after a move in a run. How many different observations could have
occurred at that move?

> **Last-departure theorem.** If the step on complete configurations is
> bijective, the future determines the preceding site. If the walker ever
> reads that site again, exactly one preceding observation fits. Otherwise
> the possible preceding observations are in bijection with the alphabet,
> via the symbol **written** at that site.

This counts observations. Many tapes can give the same observations.
The sites can form any set. There is no assumption of a lattice, periodic
motion, finite control or a finite alphabet.

## Proof

1. **Locate the site.** Suppose two moves give the same next head but
   write at distinct sites. Put both writes on one output tape. For each
   move, restore its old symbol at its own site and give it its old head.
   The resulting configurations are distinct and step to the same output,
   contradicting injectivity. The same argument at a common site shows
   that the next head and the written symbol determine the preceding
   observation uniquely.
2. **If the walker returns**, the first return reads exactly what the
   preceding move wrote. This fixes the observation by step 1. A stay
   counts as a return at the very next tick.
3. **If it never returns**, take the tape immediately after the move and
   put any symbol at the preceding site. This leaves the whole observed
   future unchanged. Surjectivity supplies a predecessor. By step 1 it
   wrote at this site and its observation is unique for that symbol. ∎

[SingleSite.lean](../TurmiteInterop/SingleSite.lean) proves this as
`predecessor_alphabet`. Even for an irreversible rule, `possible_iff`
gives an exact test. A candidate must produce the required next head,
and its write must match the first future read of its site, if any.
These conditions suffice because restoring the candidate's old symbol
affects only that site.

## Exact onset at any positive clock

For a bijective step, take a realised reference whose observations translate
by a fixed drift at lag `p > 0` from clock zero. Keep its observations
from clock 1 onwards. Allow any initial head and arbitrary finite changes
to a fixed background, with the reference tape in that same class.

For **every** `k ≥ 0` we can place this continuation at `k+1` with exact
observation onset there **if and only if** the reference move at zero is
a last departure and there are at least two symbols. With `A` colours
there are then exactly `A−1` alternative observations at `k`. The theorem
`SingleSite.entry_by_write` identifies each one by the colour it leaves.

Indeed, the observation at `k+p` is already fixed by the continuation.
Translation is injective, so changing the observation at `k` makes the
comparison at `k` fail while all later comparisons still hold. Rewind
the chosen predecessor `k` moves. Each inverse step touches just one
cell, preserving finite paint. The argument works for any tape class
closed under single-cell edits and any injective transformation of
observations in place of translation.

[SteadyEntry.lean](../TurmiteInterop/SteadyEntry.lean) specialises the
result to the existing finite-state grid model in any dimension. Here
injectivity suffices. The outgoing control fixes the displacement, and
the map from (control, read) to (new control, write) is a permutation of
a finite set. All cyclic turn words pass this test. For the binary
[104-step highway](BusyAntGeometry.md#the-canonical-cycle) the 22 last
departures each give exactly one alternative observation.

## Where the hypotheses matter

[Three checked examples](../Tests/SingleSite.lean) show the limits.
An erasing rule can start translating exactly at clock 1 while immediately
rereading the site. A reversible walker can swap its control and the read
symbol, so two predecessors can read the same colour and leave different
writes. With infinitely many head states an injective rule can remember
the entire input in its head and allow just one predecessor even at a last
departure.

Merlin, Liam Welsh’s ChatGPT assistant, supplied the original BusyAnt
last-departure argument. Codex generalised it and formalised the results
in Lean. Run `python3 -B scripts/verify.py --fresh` to check the proofs.
