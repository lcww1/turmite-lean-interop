#set document(title: "One ant path, every multiple of 18", description: "Positional and observational highways for a repeated turn rule. TurmiteLean Interop research note.")
#let ink = rgb("#172D3F")
#let teal = rgb("#006B67")
#let muted = rgb("#415A6A")
#let rust = rgb("#9e3b19")
#let pale = rgb("#edf5f4")
#let linecol = rgb("#b5cbcd")
#let sans = "Arial"
#let label(body) = text(font: sans, weight: "bold", size: 9pt, tracking: 0.7pt, fill: teal, body)
#let cap(body) = block(width: 100%, above: 8pt, below: 9pt)[
  #set text(font: sans, size: 9.5pt, fill: muted)
  #set par(leading: 4.2pt, justify: false)
  #body
]
#let rule = line(length: 100%,stroke: 0.55pt + linecol)
#let panel(body) = block(width: 100%,fill: pale,stroke: (left: 2pt + teal),inset:(x: 12pt,y: 8pt),above: 11pt, below: 12pt)[#body]
#let sec(s) = block(above: 16pt,below: 8pt)[#text(size: 14pt,weight:"bold", fill:teal)[#s]]
#let title(s) = block(above:0pt, below:10pt)[#text(size:23pt,weight:"bold", fill:ink)[#s]]
#let ref(n) = text(fill:teal, size:10.4pt, weight:"bold")[#box[\[#n\]]]
#let term(s) = text(font:"DejaVu Sans Mono",size:9pt,fill:teal,s)
#let citeurl(url,body) = link(url, text(fill:teal,body))
#set page(paper:"a4", margin:(top:70pt,bottom:58pt,left:64pt,right:64pt),
  header: context [
    #set text(font:sans,size:9pt,fill:muted)
    #label[GENERALIZED LANGTON ANTS] #h(1fr) Research note #h(6pt) / #h(6pt) 29 December 2026
    #v(-3pt)
    #rule
  ],
  footer: context [
    #rule
    #v(-3pt)
    #set text(font:sans, size:9pt,fill:muted)
    Positional and observational highways #h(1fr) #citeurl("https://github.com/lcww1/turmite-lean-interop/tree/main/studies/diagonal-highways")[Paper and proofs on GitHub] #h(13pt) #text(weight:"bold",fill:ink)[#counter(page).display("1") / 4]
  ])
#set text(font:"Libertinus Serif", size:12pt, fill: ink,lang:"en")
#set par(justify:true,leading:6.6pt,spacing:10.2pt)
#show math.equation: set text(font:"New Computer Modern Math",size:11.8pt)
#show math.equation.where(block:true): set block(above:10pt,below:10pt)
#show raw: set text(font:"DejaVu Sans Mono",size:9.3pt,fill:teal)
#let llr = box[#text(font:sans, weight:"bold")[LLR]]
#let six = box[#text(font:sans, weight:"bold")[LLRLLR]]
#let title1 = text(weight:"bold",size:29pt,fill:ink)[One ant path, every multiple of 18]

#block(below: 9pt)[#title1]
#text(size:15pt,style:"italic",fill:teal)[Positional and observational highways for a repeated turn rule]
#v(10pt)
*Abstract.* Fix the six-phase rule #six. Changing the initial colour on a single diagonal lets us prescribe any positive multiple of 18 as the least period of the observed highway, or prevent such a period altogether. The ant takes exactly the same steps in every case. We prove an exact criterion for each starting time from move 55 onward. One marked cell already gives an arbitrarily long delay between repetition of the path and repetition of the observations. The proofs cover every literal power of #llr with at least two copies.

#sec[1. What repeats?]
On the square lattice, start at the origin facing north, with east and north positive. The rule is $w = ("LLR")^k$ with $k ≥ 2$. Each cell has a phase in $\{0, …, 3k-1\}$. At time $t$, after $t$ completed moves, the ant has position $X_t$ and incoming heading $H_t$. It reads phase $C_t$ at $X_t$, turns according to letter $C_t$ of $w$ (indexed from zero), increments that cell modulo $3k$, and steps forward. The letters L and R denote quarter-turns left and right.

For $p>0$ and a nonzero vector $v$, a *positional highway* from $A$ means $X_(t+p)=X_t+v$ for every $t ≥ A$. An *observational highway* also requires $H_(t+p)=H_t$ and $C_(t+p)=C_t$ for those same times. We call $p$ the lag and $v$ the drift. The least lag minimizes over possible onsets and drifts. No translation of the entire tape is required.

The distinction is visible already in #six. Phases 2 and 5 both instruct a right turn. A record of the moves cannot distinguish these phases, but an observer who reads the full six-colour alphabet can. Throughout, we keep the literal alphabet, even when the word is a power.

#sec[2. Write a binary sequence on the diagonal]
Let $b_0,b_1,…$ be arbitrary bits. At $z_q=(2-q,-1-q)$ put phase $3b_q$. All other cells start at phase zero. The ant turns according to phase modulo three, so every such board has the same trajectory as the blank board (all phases zero).

#panel[
  *Theorem 1 (periods).* The path has least lag 18. The complete list of observational lag and drift pairs is
  $ (18d, (-d,-d)) quad "for" quad d ≥ 1 quad "such that" quad b_(q+d)=b_q " eventually." $
  Here “eventually” means for every sufficiently large index $q$.
]

#image("figures/patterns.pdf",width:100%,alt:"Rows show a mark at index four, at multiples of three, and at squares. The observed least lags are 18, 54 and nonexistent.")
#cap[*Figure 1.* Initial phases at indices 0 to 16. Filled circles represent phase 3, open circles phase 0. Continue each rule indefinitely. The path in all three rows translates one cell southwest every 18 moves.]

#pagebreak()
#title[Why the last visit matters]
#sec[3. The blank orbit and the marked sites]
We use the #six prefix certificate #ref(4) and the power projection #ref(5). Each word here is #six followed by a suffix. Write $t=0$ for the initial departure. On the blank board the positions translate by $(-1,-1)$ at lag 18 exactly from time 38, and the observations do so from time 55. Every eventual positional lag is divisible by 18, already by the first coordinate. Iterating the known translation and comparing at a common late time forces drift $v_d=(-d,-d)$ at lag $18d$.

*Lemma (last visit).* The last departure from $z_q$ is at $T_q=55+18q$.

*Proof.* The first block starts at $X_55=(2,-1)$. Its 18 departures have second coordinate at most $-1$, with equality only at the start. These two finite facts are checked in Lean. Every later block is a translated copy. Thus $X_(T_q)=z_q$. All subsequent departures in block $q$ and all departures in later blocks lie strictly below the row of $z_q$. #h(0.5em)$square$

#v(4pt)
#image("figures/visits.pdf",width:100%,alt:"Two successive 18-move blocks with time labels on a coordinate grid. Cell (1,−2) is visited at times 57 and 73. The first departure in each block is uniquely highest.")
#cap[*Figure 2.* Each label gives the departure time or times at that cell within the block. The highlighted cell $(1,-2)$ occurs at 57 and again at 73. Its last visit, at 73, determines the final obstruction for a single mark there.]

#sec[4. How the colours encode the bits]
Write $M(z)$ for the initial phase of site $z$, and $C_t^0$ for the blank read. The path and heading are independent of the marks. Indeed, coincident visits increment both tapes at exactly the same cells. A difference divisible by three stays divisible by three modulo $3k$, so the next turn also agrees. Induction gives
$ C_t equiv C_t^0 + M(X_t) quad (mod 3k). $
In particular, equality of two blank reads makes the two marked reads equal exactly when their initial phases agree. The phases 0 and 3 are distinct because $k ≥ 2$.

#panel[
  *Theorem 2 (exact cut).* Fix $A ≥ 55$ and $d ≥ 1$. There is an observational highway from $A$ with lag $18d$ and drift $v_d$ if and only if
  $ b_(q+d)=b_q quad "for every" quad q ≥ 0 quad "with" quad T_q ≥ A. $
]

Here $A$ counts moves and $q$ counts blocks. A mark can affect several earlier departures. The condition on its last visit $T_q$ captures them all.
#pagebreak()
#title[Exact delays and aperiodic observations]
#sec[5. Proof of the criterion]
*Necessity.* Compare the departures at $T_q$ and $T_(q+d)=T_q+18d$ whenever $T_q ≥ A$. They are at $z_q$ and $z_(q+d)$. The blank reads agree. Equality of the marked reads therefore gives $3b_q=3b_(q+d)$ modulo $3k$, hence equality of the bits.

*Sufficiency.* Take any $t ≥ A$. Positions and incoming headings match under the proposed translation, and the blank reads agree. If $X_t=z_q$, then $T_q ≥ t$ by the lemma and $X_(t+18d)=z_(q+d)$. The assumed bit equality makes the initial phases coincide.

Conversely, suppose $X_(t+18d)=z_j$. The lemma gives $55+18j ≥ t+18d ≥ 55+18d$, so $j ≥ d$. Translating back gives $X_t=z_(j-d)$, covered by the preceding case. If neither position is on the indexed diagonal, both initial phases are zero. Thus every read agrees, proving Theorem 2. #h(0.5em)$square$

Any eventual observational highway may be restricted to start at or after 55. Its lag and drift must be $18d$ and $v_d$ by the positional result. Conversely, if $b_(q+d)=b_q$ for all $q ≥ Q$, apply Theorem 2 at $A=T_Q$. This proves Theorem 1. #h(0.5em)$square$

#sec[6. Three consequences for a single path]
*One mark.* Let $b_q=1$ only at $q=r$. The comparison at $T_r$ fails for $d=1$, and every required comparison after it succeeds. Failure at $T_r$ excludes every earlier onset as well. The least observed lag is 18 and the two exact onsets at this lag are
$ A_"pos"=38, quad A_"obs"=56+18r. $
For $r=1000$ the ant encounters the mark at $(-998,-1001)$ for the last time at move 18,055. Under #six the observed phases there and 18 moves later are 2 and 5. They prescribe the same turn. The first valid cut is 18,056.

#block(above:10pt, below:10pt)[
  #set text(font:sans,size:9.4pt)
  #set par(justify:false)
  #table(
    columns: (1fr,1fr,1.1fr,1.1fr), align:(left,right,right,right),
    stroke: (x:none, y:0.4pt+linecol), inset:(x:6pt,y:5.2pt),
    fill:(x,y)=>if y==0 { pale },
    table.header([*Time* $t$],[*Read at* $t$],[*Read at* $t+18$],[*Position shift*]),
    [18,055],[#text(fill:rust,weight:"bold")[2]],[#text(fill:rust,weight:"bold")[5]],[$(-1,-1)$],
    [18,056],[5],[5],[$(-1,-1)$]
  )
  #v(1pt)
  #text(fill:muted)[Golly 5.0 endpoint check for #six. The proof above establishes all later comparisons.]
]

*Every multiple.* Mark precisely the multiples of a fixed $m ≥ 1$, including zero. The bits have period $m$. Every eventual period $d$ must take a sufficiently large multiple of $m$ to another multiple, so $m$ divides $d$. The least observed lag is exactly $18m$.

*No observed highway.* Mark precisely the squares, including zero. Given $d ≥ 1$, choose $n$ arbitrarily large with $2n+1>d$. Then
$ n^2 < n^2 + d < (n+1)^2. $
The bits disagree at $n^2$ and $n^2+d$ arbitrarily late. Theorem 1 rules out every positive observational lag, even though the positional highway still starts at 38.

For finite initial paint the published interoperability theorem #ref(7) preserves every eventual lag and drift. The one-mark example excludes a uniform bound on its onset delay. The squares show why the implication from position to observation fails for arbitrary infinite boards.

#pagebreak()
#title[Prior work and verification]
#sec[7. Scope of the contribution]
Gajardo's one-head framework separates the state and symbol sequence from the head itinerary #ref(1). Gajardo, Lutfalla and Rao describe the 18-step #llr highway #ref(2). Lutfalla's finite-configuration definition pairs periodic symbols with a translating trajectory #ref(3). Here we explicitly record incoming heading, allow any candidate lag and extend the predicates to infinite boards. The squares construction lies outside that finite-configuration definition.

The exact blank thresholds come from TurmiteLean #ref(4). Earlier seed-edit work already decides when a finite edit preserves every pose #ref(6). McNamara #ref(8) gives a general finite-exception method, identifies the onset after the last exceptional read and tests a distant turn-preserving edit of RLRL. The finite formula here specializes that mechanism to a family with a certified last visit. We make no priority claim for the delay mechanism.

The additional result is an exact two-way correspondence for *arbitrary* diagonal sequences, including infinite support, on a single fixed path. The proof exploits the repeated word to change phases without altering any turn. The result concerns this diagonal family and gives no classification for primitive rules.

#sec[8. Machine checks]
The accompanying Lean 4.37.1 project imports #ref(7) and module adaptations of #ref(4) and #ref(5). In the namespace #term("PowerTransfer.Eighteen"), the main declarations are #term("diagonal_spectrum") (Theorem 1), #term("diagonal_cut_iff") (Theorem 2), #term("single_mark"), #term("every_multiple") and #term("finite_paint_essential"). From the supplied #term("proofs") directory run #term("python3 -B scripts/verify.py --fresh"). The new development passed fresh kernel replay and an audit of 19 declarations. This is separate from the library's Comparator run. Neither the diagrams nor the Golly sample enters the proof.

#sec[References and source links]
#let item(n,body) = block(above:6pt,below:6pt)[
  #set par(leading:4.2pt, justify:false)
  #set text(size:10.6pt)
  #grid(columns:(22pt,1fr),[#ref(n)],[#body])
]
#item(1)[A. Gajardo. #citeurl("https://frac.greyc.fr/sites/frac.greyc.fr/files/en17x24.pdf#page=65")[Sofic One Head Machines]. Journées Automates Cellulaires (2008), pp. 54–64, especially p. 55.]
#item(2)[A. Gajardo, V. H. Lutfalla and M. Rao. #citeurl("https://doi.org/10.1007/s11047-025-10018-9")[Ants on the highway]. Natural Computing (2025). See #citeurl("https://arxiv.org/pdf/2409.10124#page=11")[arXiv:2409.10124v1, Remark 2].]
#item(3)[V. Lutfalla. #citeurl("https://arxiv.org/abs/2505.05426")[Sideways on the highways]. arXiv:2505.05426 (2025), §2.2, Definition 3.]
#item(4)[L. Welsh. #citeurl("https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/LLRLLR.lean")[TurmiteLean, LLRLLR prefix certificate]. Revision #term("2dc0a68").]
#item(5)[L. Welsh. #citeurl("https://github.com/lcww1/turmite-lean/blob/764a3c617c38149d0c51793cbf034d2f296c6066/studies/short-powers/Power.lean")[TurmiteLean, Short literal powers]. Revision #term("764a3c6").]
#item(6)[L. Welsh. #citeurl("https://github.com/lcww1/turmite-lean/blob/3f87fc8d87abc4e61f92ad000ad06677f0f7da45/README.md#decide-the-effect-of-finite-seed-edits")[TurmiteLean, Finite seed edits]. Revision #term("3f87fc8").]
#item(7)[L. Welsh. #citeurl("https://github.com/lcww1/turmite-lean-interop/tree/v0.1.0")[TurmiteLean Interop v0.1.0]. Revision #term("27665fe"). See #term("fixed_period_iff") and #term("run_eq").]
#item(8)[T. McNamara. #citeurl("https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#why-a-finite-list-suffices")[Exact read footprint of a certified highway]. Finite colour exceptions and replay, research log, revision #term("6c0d87c").]

#v(4pt)
#cap[Liam Welsh directed the study. OpenAI Codex developed the new arguments, formal proofs and exposition. The priority assessment is provisional. No independent human review is claimed.]
