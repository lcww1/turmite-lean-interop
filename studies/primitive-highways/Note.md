# Which positional highways determine their observations?

*Primitive LLR, compatible phases and translating trajectories*

Research note for review · 29 December 2026

**Abstract.** Fix every position of a cyclic word ant, from its first step through an eventual translating highway of least lag $p$. Which observation periods can a different initial colouring produce on this same path? Either all compatible colourings have least observed lag $p$ from a common sufficient cut, or every positive multiple of $p$ occurs as a least observed lag and some colouring gives no observed highway. A finite test on one sufficiently late block separates the two cases. The primitive rule LLR exhibits the second behaviour on its familiar 18-move path. We give all its compatible colourings and exact onset times. A separate calculation applies the test to the illustrated Turmite Highway Atlas.

[Lean declarations](README.md) · [General theorem](../../TurmiteInterop/Classification.lean) · [Reproduction and data](survey/)

## 1. A cell that cannot report its second turn

A word of $n$ letters L and R describes a square-lattice ant. At time $t$, after $t$ moves, the head at $X_t$ reads the old phase $C_t$, turns from its incoming heading $H_t$ according to letter $C_t$, increments that cell modulo $n$ and moves one square. Phases start at zero in the word. A word is primitive if it is no shorter word repeated two or more times.

Suppose the rule is LLR. An observer who sees a left turn knows that the old phase was either 0 or 1. A second departure from the same cell distinguishes these possibilities. Starting at 0 gives LL, while starting at 1 gives LR. If the ant never returns, the distinction is lost to an observer of the path. Knowledge of the entire infinite trajectory does not help.

A **positional highway** from cut $A$ has $X_{t+p}=X_t+v$ for all $t\ge A$, with $p>0$ and $v\ne0$. An **observational highway** additionally has $H_{t+p}=H_t$ and $C_{t+p}=C_t$. We minimise the lag over all cuts and displacements. No condition is placed on the rest of the tape after the head passes.

This extends the initial boards under consideration beyond the finite configurations in [Lutfalla, Definition 3](https://arxiv.org/pdf/2505.05426#page=4). The observation agrees with the state, read and position in [Boersma's machine formalisation](https://github.com/oliverboersma/langtons-ant-4x4/blob/5596abe20bf15174450d7d2b05ef32931a3fd680/lean/Steady.lean#L227-L230). For finitely painted starts, the [fixed-period theorem](../../TurmiteInterop/Bridge.lean) already ensures agreement on all eventual lag and displacement pairs. Their earliest cuts can differ.

## 2. All colourings on the primitive LLR path

**Theorem 1.** Fix the entire LLR path from a blank board, facing north at the origin, with east and north positive. The initial phase may be chosen independently as 0 or 1 at

$$z_q=(-1-q,-2-q),\qquad q=0,1,2,\ldots.$$

All other visited sites must start at 0. Unvisited sites are unrestricted within the alphabet. These conditions suffice. Write $b_q$ for the choice at $z_q$. The complete list of eventual observed lag and drift pairs is

$$ (18d,(-d,-d))\quad\text{for integers }d\ge1\text{ with }b_{q+d}=b_q\text{ eventually}. $$

**Proof.** The 18-step geometry is known. [Gajardo, Lutfalla and Rao, Remark 2](https://arxiv.org/pdf/2409.10124#page=11) give the fundamental highway. The [earlier Lean certificate and projection](../diagonal-highways/proofs/PowerTransfer/Eighteen.lean) give positional onset 38, drift $(-1,-1)$ and divisibility of every positive positional lag by 18. The projected walk has the three literal phases of LLR.

Every site seen before time 55 has a second departure by time 68. Across times 55 to 72 the values of $x-y$ are

```text
3 4 3 4 3 4 5 4 3 4 5 4 3 2 1 2 3 2
```

Only time 69 has value 1, at $(-1,-2)$. The earlier sites on this line are $(0,-1)$ and $(1,0)$. Translation preserves $x-y$, so each $z_q$ is visited exactly once at $69+18q$. For each of the other 17 times the [finite witness table](Primitive/Geometry.lean) supplies a distinct departure at the same cell at time 38 or later. Adding $18q$ to both times transports every witness. This proves the entire visit partition. The two-turn observation in §1 now forces every indicated zero. Conversely the permitted choices preserve every turn by induction.

On blank the headings and reads repeat from 39. At 38 the incoming heading is north, whereas at 56 it is south. The [cut proof](Primitive/Cuts.lean) projects the repeating six-phase blank reads modulo three and checks the intervening finite comparisons. The only new reads are the bits at the single visits. For precision put $c_0=0$ and $c_{q+1}=b_q$. For $d\ge1$ the proposed observation holds from $A$ exactly when

$$ A\ge39\quad\text{and}\quad c_{i+d}=c_i\quad\text{for every }i\ge0\text{ with }51+18i\ge A. $$

Indeed, 51 is the first time at or after 39 congruent to 69 modulo 18. It reads the unchanged phase 0 at $(0,-1)$. Every later time in that residue class reads the corresponding bit. All other comparisons agree with blank. Passing to eventual equality proves the theorem. □

| Indices carrying phase 1 | Least observed lag | First cut at that lag |
| --- | ---: | --- |
| None | 18 | 39 |
| Only $q$ | 18 | $70+18q$ |
| Multiples of $m\ge1$, including zero | $18m$ | 52 if $m=1$, otherwise 39 |
| Squares, including zero | None | None |

For a single mark the comparison fails at its departure and succeeds thereafter. For multiples, the only possible early failure at the claimed lag is the comparison starting at 51. For squares, every fixed $d>0$ eventually gives $j^2<j^2+d<(j+1)^2$. The least positional lag remains 18 in all four rows. The last two rows use infinite paint. [Lean proofs of the consequences](Primitive/Spectrum.lean)

## 3. An arbitrary translating path

**Theorem 2.** Take any valid initial tape and a positional highway of least lag $p$ with displacement $v$. Fix the initial pose and every position, including the transient. Exactly one of the following holds.

1. **Rigid.** There is a common cut from which all compatible tapes repeat observationally at lag $p$ with drift $v$. This lag is least.
2. **Flexible.** For each $m\ge1$ a compatible tape has least observed lag $mp$. Another compatible tape has no observational highway. When the reference is finitely painted, one can also change just one cell to delay the onset at lag $p$ past any prescribed bound while retaining finite paint.

**Proof.** At a site $z$ let the rank $r_t(z)$ count earlier departures from $z$. A candidate starting phase $a$ gives read $(a+r_t(z))\bmod n$ whenever the head departs there. It is admissible if each such read gives the required turn. An identical path forces the same turn at every step. Conversely, choosing any admissible phase at each site preserves the whole path by induction. This is the [sitewise compatibility lemma](../../TurmiteInterop/Itinerary.lean).

Let the positional cut be $N$. Choose $K>N$ so the trajectory from $K$ onward misses every site occupied up to and including $N+p$. This is possible because each residue class of times advances by a fixed nonzero drift. For $t\ge K$ the visits to $X_{t+p}$ are exactly the visits to $X_t$ shifted by $p$. There are no unmatched early visits in either direction. The time shift preserves chronological rank and the required turns, hence the entire set of admissible phases. This is the [transport lemma](../../TurmiteInterop/VisitTransport.lean).

It suffices to test the sites at times $K$ to $K+p-1$. Each has a finite visit list, with an explicit bound from [the return-lag estimate](../../TurmiteInterop/Geometry.lean). If every set is a singleton, the same initial phase is forced at corresponding sites. Their ranks agree and so do their reads. Incoming headings already match. This proves rigidity.

Otherwise, take two admissible phases on one group of translated sites. Use the two phases to write an arbitrary binary sequence along that ray. Elsewhere choose a fixed representative for each admissible set. Every shift by $dp$ preserves visit rank and moves $d$ sites along the ray. After a finite initial boundary, the translated old reads agree exactly when the binary sequence repeats at lag $d$. The forward implication follows by sampling the chosen ray. For the reverse implication, a translated site on the ray has its predecessor on the ray except at the first $d$ sites, which the tail eventually avoids.

Every positive positional lag is divisible by $p$. Subtract the smaller translation from the larger until the remainder is less than $p$. A positive remainder with zero drift would confine the tail to a finite set, and nonzero drift would contradict minimality. Thus every observational lag has been accounted for. Marking multiples and squares as in Theorem 1 proves flexibility. For a finite reference, change a single sufficiently distant site on the ambiguous ray after the reference reads have begun repeating. Its read differs from its successor one period later. The finite-paint theorem restores eventual agreement. □

The [general spectrum](../../TurmiteInterop/PathSpectrum.lean) applies to any compatible tape. Its possible multipliers $d$ are exactly those for which the **initial** phases along the path at $t$ and $t+dp$ agree eventually. The construction in the proof is one way of realising those periods.

## 4. Testing the Atlas

For a blank start, group departures in one block modulo integer multiples of the full drift. At a sufficiently far site each member of its group contributes one departure. If the smallest group has size $m$, the path is flexible precisely when a nonzero cyclic rotation of the rule agrees with its first $m$ letters. A rotation failing within those letters fails on every larger group as well. [Lean rotation criterion](../../TurmiteInterop/RotationTest.lean)

In the [pinned illustrated Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) the test classified **4,810 of 4,843 primitive spellings as flexible**. Among 1,788 primitive spellings with their own trace, 1,755 were flexible. All 3,055 remaining primitive spellings reused another trace and were flexible. These counts describe this collection. They do not estimate the frequency among all primitive rules.

Single visits explain many examples but are unnecessary. In the period-844 path of $L^{14}RL$, the minimum count is 13 and starting phases 0 and 1 both supply thirteen left turns. In contrast, the period-1,000 path of LLRLRRLR has minimum count two and only phase 0 supplies LL. The [survey](survey/) checks the recorded periods and visit counts computationally. These counts are inputs to the Lean rotation test. The direct proof for LLR has no such external input.

## 5. Relation to prior work

[Gajardo's symbolic treatment](https://dmtcs.episciences.org/articles/2312/download#page=4) and [one-head machine framework](https://frac.greyc.fr/sites/frac.greyc.fr/files/en17x24.pdf#page=65) distinguish information in the observations from the itinerary. [Lutfalla](https://arxiv.org/pdf/2506.10482#page=6) discusses different traces at equal period and drift. Here every individual position is prescribed.

Tim McNamara's **[exact read footprint](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L653)** supplies the grouping by drift, chronological ranks and last-exception argument. His project already documented a [primitive example with single-visit colour substitutions](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L224-L231). Welsh's [finite edit study](https://github.com/lcww1/turmite-lean/blob/3f87fc8d87abc4e61f92ad000ad06677f0f7da45/TurmiteLean/Highways/FiniteSeedExamples.lean) used the first site from Theorem 1 with the six-phase rule. The [earlier note](../diagonal-highways/) used a different ray and a phase offset of three. This extension classifies every compatible LLR tape and proves the alternative for arbitrary translating word-ant paths. Priority remains provisional.

Liam Welsh directed the study. OpenAI Codex developed the new Lean proofs, survey and exposition. The [verification guide](README.md#verification) describes the mechanical checks. No independent human review is claimed.
