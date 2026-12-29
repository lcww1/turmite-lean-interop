# Which positional highways determine their observations?

*Primitive LLR, compatible phases and translating trajectories*

Research note · 29 December 2026

**Abstract.** Fix a cyclic L/R ant’s initial pose and every position on a path that eventually translates with least lag $p$. Which observation periods can other initial colourings produce? Either every compatible colouring repeats the heading and read phase at lag $p$ from a common cut, or every positive multiple of $p$ occurs as a least observed lag and some colouring gives no observational highway. Only tapes with infinitely many initially nonzero cells can give a larger least lag or no observational highway. On a flexible path with a finitely painted reference, even one edit can delay the onset arbitrarily. Given the translating path, we bound how far one must look to distinguish the cases. We classify all compatible tapes and exact cuts for primitive LLR and apply the criterion computationally to the illustrated Turmite Highway Atlas.

[Lean declarations](README.md) · [General theorem](../../TurmiteInterop/Classification.lean) · [Reproduction and data](survey/)

## 1. What the path reveals

A nonempty word of $n$ letters L and R governs one ant on the square lattice. An initial tape assigns each cell one of the phases $0,\ldots,n-1$. Blank means all zero. After $t$ moves the ant at $X_t$ reads the old phase $C_t$, turns left or right from its incoming heading $H_t$ according to letter $C_t$ (indexed from zero), increments that cell modulo $n$ and moves one square. A **compatible** tape preserves the initial pose and every position, including the transient. A **primitive** word cannot be written as two or more copies of a shorter word.

Suppose the rule is LLR. An observer who sees a left turn knows that the old phase was either 0 or 1. A second departure from the same cell distinguishes these possibilities. Starting at 0 gives LL, while starting at 1 gives LR. If the ant never returns, the distinction is lost to an observer of the path. Knowledge of the entire infinite trajectory does not help.

A **positional highway** from cut $A$ has $X_{t+p}=X_t+v$ for all $t\ge A$, with $p>0$ and $v\ne0$. An **observational highway** additionally has $H_{t+p}=H_t$ and $C_{t+p}=C_t$. We minimise the lag over all cuts and displacements. At a specified lag and drift, the onset is the earliest valid cut. We impose no periodicity on the rest of the tape.

This extends the initial boards under consideration beyond the finite configurations in [Lutfalla, Definition 3](https://arxiv.org/pdf/2505.05426#page=3). The observation agrees with the state, read and position in [Boersma's machine formalisation](https://github.com/oliverboersma/langtons-ant-4x4/blob/5596abe20bf15174450d7d2b05ef32931a3fd680/lean/Steady.lean#L227-L230). For finitely painted starts, the [fixed-period theorem](../../TurmiteInterop/Bridge.lean) already ensures agreement on all eventual lag and displacement pairs. Their earliest cuts can differ.

## 2. All colourings on the primitive LLR path

**Theorem 1.** Fix the entire LLR path from a blank board, facing north at the origin, with east and north positive. The initial phase may be chosen independently as 0 or 1 at

$$
z_q=(-1-q,-2-q),\qquad q=0,1,2,\ldots.
$$

All other visited sites must start at 0. Unvisited sites are unrestricted within the alphabet. These conditions suffice. Write $b_q$ for the choice at $z_q$. The complete list of eventual observed lag and drift pairs is

$$
(18d,(-d,-d))\quad\text{for integers }d\ge1\text{ with }b_{q+d}=b_q\text{ eventually}.
$$

**Proof.** The 18-step geometry is known. [Gajardo, Lutfalla and Rao, Remark 2](https://arxiv.org/pdf/2409.10124#page=11) give the fundamental highway. The [earlier Lean certificate and projection](../diagonal-highways/proofs/PowerTransfer/Eighteen.lean) give positional onset 38, drift $(-1,-1)$ and divisibility of every positive positional lag by 18. The projected walk has the three literal phases of LLR.

Every site seen before time 55 has a second departure by time 68. Across times 55 to 72 the values of $x-y$ are

```text
3 4 3 4 3 4 5 4 3 4 5 4 3 2 1 2 3 2
```

Only time 69 has value 1, at $(-1,-2)$. All earlier sites on this line have nonnegative first coordinate. Translation preserves $x-y$, so each $z_q$ is visited exactly once at $69+18q$. For each of the other 17 times the [finite witness table](Primitive/Geometry.lean) supplies a distinct departure at the same cell at time 38 or later. Adding $18q$ to both times transports every witness. This proves the entire visit partition. On blank, the first two departures at each multiply visited site turn LL, forcing initial phase 0. Each single departure turns L, allowing either 0 or 1. Conversely the permitted choices preserve every turn by induction.

On blank the headings and reads repeat from 39. The incoming heading at 38 is north. At $38+18d$ it is south for every $d\ge1$, by the check at 56 and subsequent repetition. The same headings hold for every compatible tape, so no earlier cut works. The [cut proof](Primitive/Cuts.lean) projects the repeating six-phase blank reads modulo three and checks the intervening finite comparisons. The only new reads are the bits at the single visits. For precision put $c_0=0$ and $c_{q+1}=b_q$. For $d\ge1$ the proposed observation holds from $A$ exactly when

$$
A\ge39\quad\text{and}\quad c_{i+d}=c_i\quad\text{for every }i\ge0\text{ with }51+18i\ge A.
$$

Indeed, 51 is the first time at or after 39 congruent to 69 modulo 18. It reads phase 0 at $(0,-1)$. Every later time in that residue class reads the corresponding bit. All other comparisons agree with blank. Passing to eventual equality proves the theorem. □

| Indices carrying phase 1 | Least observed lag | First cut at that lag |
| --- | ---: | --- |
| None | 18 | 39 |
| Only $q$ | 18 | $70+18q$ |
| Multiples of $m\ge1$, including zero | $18m$ | 52 if $m=1$, otherwise 39 |
| Squares, including zero | None | None |

For a single mark the comparison fails at its departure and succeeds thereafter. For multiples of $m$, comparing at a sufficiently large multiple shows that any eventual bit period $d$ must satisfy $m\mid d$. At lag $18m$ only the comparison starting at 51 can fail after cut 39. It fails exactly when $c_m=b_{m-1}=1$, that is, when $m=1$. For squares, every fixed $d>0$ eventually gives $j^2<j^2+d<(j+1)^2$. The least positional lag remains 18 in all four rows. The last two rows use infinite paint. [Lean proofs of the consequences](Primitive/Spectrum.lean)

## 3. An arbitrary translating path

**Theorem 2.** Take any valid initial tape and a positional highway of least lag $p$ with displacement $v$. Fix the initial pose and every position, including the transient. Exactly one of the following holds.

1. **Rigid.** There is a common cut from which all compatible tapes repeat observationally at lag $p$ with drift $v$. This lag is least.
2. **Flexible.** For each $m\ge1$ a compatible tape has least observed lag $mp$. Another compatible tape has no observational highway. The latter case and all $m>1$ require infinite paint by the finite-paint theorem. When the reference is finitely painted, one can also change just one cell to delay the onset at lag $p$ past any prescribed bound while retaining finite paint.

**Proof.** At a site $z$ let the rank $r_t(z)$ count earlier departures from $z$. A candidate starting phase $a$ gives read $(a+r_t(z))\bmod n$ whenever the head departs there. It is admissible if each such read gives the required turn. The prescribed initial heading and successive steps fix every turn. Conversely, independent admissible choices preserve the path by induction. This [sitewise compatibility lemma](../../TurmiteInterop/Itinerary.lean) uses the same persistence of phase differences as [McNamara’s finite-board comparison](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L643-L653), here with arbitrary support.

Let $N$ be a positional cut. We need $K>N$ such that no site visited from $K$ onward was occupied through time $N+p$. One explicit choice is

$$
K=N+(N+p+1)p.
$$

Indeed, write $t=N+r+qp$ with $0\le r<p$. For $t\ge K$ the distance in lattice steps from $X_{N+r}$ to $X_t$ is $q\lVert v\rVert_1\ge N+p+1$. Every site through time $N+p$ is within $N+p$ steps of $X_{N+r}$. This proves the [bound](../../TurmiteInterop/Geometry.lean).

For $t\ge K$, shifting times by $p$ gives a bijection between visits to $X_t$ and visits to $X_{t+p}$. Every visit on either side is later than $N+p$, so both forward and backward translation are valid. Incoming headings agree after $N$ by translating the preceding step. The shift preserves chronological rank and required turns, hence the entire set of admissible phases. This is the [transport lemma](../../TurmiteInterop/VisitTransport.lean).

It suffices to test the sites at times $K$ to $K+p-1$. For the site at time $t$ the [finite check](../../TurmiteInterop/PhaseChoices.lean) considers all departures from time zero through $t+\operatorname{horizon}(p,v)$, using the [return-lag estimate](../../TurmiteInterop/Geometry.lean). This presupposes the positional highway and its least lag. If every set is a singleton, the same initial phase is forced at corresponding sites. Their ranks agree and so do their reads. Incoming headings already match. This proves rigidity.

Otherwise, take two distinct admissible phases at one block site $z$. They remain admissible at every $z+iv$ for $i\ge0$. Use the two phases to write an arbitrary binary sequence along that ray. Elsewhere choose a fixed representative for each admissible set. Every shift by $dp$ preserves visit rank and moves $d$ sites along the ray. Adding the same rank modulo $n$ preserves and reflects equality of phases. After a finite initial boundary, the translated old reads agree exactly when the binary sequence repeats at lag $d$. The forward implication follows by sampling the chosen ray. For the reverse implication, a translated site on the ray has its predecessor on the ray except at the first $d$ sites, which the tail eventually avoids.

Every positive positional lag is divisible by $p$. Subtract the smaller translation from the larger until the remainder is less than $p$. A positive remainder with zero drift would confine the tail to a finite set, and nonzero drift would contradict minimality. At lag $dp$, iteration forces drift $dv$. Thus every observational lag has been accounted for. Marking multiples and squares as in Theorem 1 proves flexibility. For a finitely painted reference, choose a site on the ambiguous ray with a visit later than both the proposed bound and the reference onset. Change its initial phase to a different admissible one. Its read now differs from the unchanged read one period later at a distinct site. The finite-paint theorem restores eventual agreement. The two cases are exclusive since a tape with no observational highway contradicts the common cut. □

The [general spectrum theorem](../../TurmiteInterop/PathSpectrum.lean) applies to any compatible tape. Its possible multipliers $d$ are exactly those for which the **initial** phases along the path at $t$ and $t+dp$ agree eventually. The construction in the proof is one way of realising those periods.

## 4. Testing the Atlas

For a blank start, group departures in one repeating block by equality modulo integer multiples of the **full** drift $v$. A phase at $b+jv$ visits $b+sv$ in epoch $s-j$. For sufficiently large $s$ every member contributes once and the transient contributes nothing. The smallest group size $m$ is therefore the minimum **total** number of visits to any site in a sufficiently late block.

At a site with $m$ visits, blank prescribes the first $m$ cyclic letters. The path is flexible exactly when some starting phase $1\le a<n$ supplies those same letters. A mismatch within $m$ letters also rules out every larger group. This uses [the local turn comparison in McNamara’s project](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/archive/2026-10-highway-preconditions/README.md#L221-L224). The [Lean rotation criterion](../../TurmiteInterop/RotationTest.lean) takes the initial zeros and visit counts as hypotheses. For a primitive word, flexibility requires $m<n$, since matching $n$ letters would fix the whole word under a nontrivial rotation. For a proper power the root length always works.

The [survey](survey/) uses Liam Welsh’s [illustrated Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6). Among **1,793 trace keys** cited by primitive spellings, **1,760** gave flexible paths. All primitive spellings citing a given key agreed in this snapshot. Different keys can still represent the same geometry. Counting literal words, **4,810 of 4,843** were flexible, including 1,755 of 1,788 with their own trace and all 3,055 reusing a trace. These figures describe a selected collection.

Single visits are unnecessary. For $L^{14}RL$ at period 844 the minimum is 13 and phases 0 and 1 both supply thirteen left turns. For LLRLRRLR at period 1,000 the minimum is two and only phase 0 supplies LL.

The counts are conditional on the Atlas’s blank-start assignments and our computational extraction of visit counts. We check the repeating blocks, including letter agreement and phase wrapping for reused traces. We rely on the Atlas for the transients leading to those blocks. Lean re-evaluates the test on the [derived rows](survey/results.csv). The direct LLR proof uses no survey input.

## 5. Relation to prior work

[Gajardo's symbolic treatment](https://dmtcs.episciences.org/articles/2312/download#page=4) and [one-head machine framework](https://frac.greyc.fr/sites/frac.greyc.fr/files/en17x24.pdf#page=65) distinguish information in the observations from the itinerary. [Lutfalla](https://arxiv.org/pdf/2506.10482#page=6) discusses different traces at equal period and drift. Here every individual position is prescribed.

[Atharva Jillhewar’s periodic-realisability criterion](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) groups phases modulo the full drift and orders visits at a physical site to construct a finite seed for the classical ant. Hao Ke uses the first differing read to analyse initial marks in [Lemma 4](https://www.kehao.me/papers/langtons-ant-four-cell-port/paper-v0.2.1-reading-20261101.pdf#page=3) and gives a finite parity test for an infinite classical trace in [Lemma 5](https://www.kehao.me/papers/langtons-ant-four-cell-port/paper-v0.2.1-reading-20261101.pdf#page=4). [Tim McNamara’s turmite-autoresearch project credits both](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L9-L16).

**McNamara’s multicolour work directly anticipates the mechanism here.** The [priority note](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/notes/highway-persistence-priority-2026-12-04.md#L48-L56) distinguishes a wrong colour from a wrong turn. In the [primitive period-118 example](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L222-L231) for RRLLRRLLLRLR, six single visits on one ray read 1 in place of 0. Both phases turn right. The motion already repeats while the prescribed colours still fail. The [finite-exception argument](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659) gives the eventual rank modulo the alphabet, tests every changed visit and identifies the strict suffix one step after the final exception at a fixed lag. This explains the last-failure calculation in §2. The [paired study of 571 plans](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/notes/highway-persistence-priority-2026-12-04.md#L202-L227) examines exceptions on the given boards. Our survey asks which *other* colourings can preserve the entire path.

Welsh’s [finite seed example](https://github.com/lcww1/turmite-lean/blob/3f87fc8d87abc4e61f92ad000ad06677f0f7da45/TurmiteLean/Highways/FiniteSeedExamples.lean) already tested phase 1 at $(-1,-2)$ for LLRLLR. The [previous note](../diagonal-highways/) realised every multiple of 18 and aperiodicity on a different ray by adding three phases, an offset unavailable for LLR.

Here we classify **all** compatible tapes and cuts for primitive LLR and prove the fixed-path alternative for arbitrary cyclic L/R words. The argument combines these earlier ideas with transport of the full admissible sets on tapes of unrestricted support. We make no claim of priority for the underlying mechanism or for the theorems.

Liam Welsh directed the study and reviewed a draft. OpenAI Codex developed the proofs, survey and exposition. Claude Code provided an external automated critique. See the [review record](REVIEW.md) and [verification guide](README.md#verification).
