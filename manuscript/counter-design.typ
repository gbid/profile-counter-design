#set document(date: none, title: "Choosing marginal counters for a Boolean conjunction", keywords: ("marginal bounds", "independent transversal", "instrumentation design"))
#set page(paper: "a4", margin: (x: 25mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: .64em)
#set heading(numbering: "1.")
#let lead(body) = text(weight: "bold", body)
#align(center)[#text(size: 22pt, weight: "bold")[Choosing marginal counters\ for a Boolean conjunction]

Technical note · 2 December 2026]

#v(6pt)
#lead[Abstract.] A profiler reports the full joint distribution on each measured group of Boolean coordinates. How much freedom can these measurements leave in the probability that every coordinate passes? For any supplied cover of $b ≥ 2$ groups, the largest possible interval width is at most $1-1/b$. We characterize equality by a packing of coordinates and give a quantitative gap when a covering partition and additional pair measurements rule out every packing. The characterization makes testing equality NP-complete. Given a menu of unit-cost pair measurements, deciding whether a budget suffices to move strictly below the bound is $Sigma^p_2$-complete, even for parts of size at most three. The model describes a choice of measurements before a workload is observed.

= The measurement problem
A trace is a failure set $F ⊆ V$ on a finite set of Boolean coordinates $V$. Each law $P$ on these traces is an admissible workload. The target $a(P)=P(F=emptyset)$ is the chance that every guard passes. A scope $S$ reports the complete probability table of $F inter S$. Write $M_H(P)$ for the collection of tables on the explicitly listed family $H$. A feasible table collection $y$ leaves a closed interval of possible target values $[ell(y),u(y)]$, by linearity and compactness of the feasible probability simplex slice. Optimizing over trace masses is the classical atom LP for event probabilities @hailperin. The width of a design is
$ W(H) = max_y (u(y)-ell(y)) = max_(M_H(P)=M_H(Q)) (a(P)-a(Q)). $
The second maximum is attained on a compact polytope. Complementing the target exchanges all-pass and any-failure probabilities without changing the width.

For example, consider the three adjacent pairs on four coordinates. One workload fails both coordinates 1 and 3 with probability one half and otherwise passes all four. A second fails exactly one of 1 and 3, chosen uniformly. The profiles agree on every adjacent pair. The all-pass rates are one half and zero. Adding the pair $\{1,3\}$ separates these particular workloads, but the pair of coordinates 2 and 4 supplies another witness to the same width. An improvement must eliminate every witness.

#lead[Three different inputs.] A numerical profile fixes $y$ and asks for its endpoints. Evaluation fixes the scope locations $H$ and maximizes over $y$. Design chooses at most $k$ new locations and then faces the worst $y$ for that choice. With the constant and measured cell indicators as features, $W(H)/2$ is the least uniform approximation error for the all-pass indicator by their linear span. In Sherstov's approximation duality, a unit-$ell_1$ signed witness orthogonal to the constant has positive and negative masses one half, and orthogonality to each cell matches the resulting laws' profiles. Conversely, half of a feasible difference has norm at most one @sherstov[Theorem 2.4 and Lemma 4.5].

#pagebreak()
= Equality in the cover bound
A supplied cover consists of $C_1,…,C_b ∈ H$ whose union is $V$. The cover may overlap. Call a subset $T$ of coordinates a _packing_ if every measured scope contains at most one element of $T$. A packing has size at most $b$ since every element must occur somewhere in the cover. For a partition, a packing of size $b$ is an independent transversal of the parts in the graph joining co-observed coordinates @loh.

#lead[Theorem 1.] For $b≥2$, $W(H)≤1-1/b$. Equality holds exactly when $H$ admits a packing of size $b$.

#emph[Proof.] Let $P,Q$ have matching profiles and let $p≤q$ be their probabilities of any failure, respectively. Let $f_i$ be their common probability of a failure in $C_i$. Then $q≤sum_i f_i≤b p$, since the cover detects every failure and each scope failure implies a global failure. Consequently $q-p≤q(1-1/b)≤1-1/b$.

Given a packing $T$ of size $b$, let $P$ fail all of $T$ with probability $1/b$ and fail nothing otherwise. Let $Q$ fail one uniformly chosen member of $T$ on every trace. Under either law each measured scope containing a packing coordinate sees just that coordinate fail with probability $1/b$. All other measured scopes always pass. Thus the laws agree locally and $q-p=1-1/b$.

Conversely, an attaining pair at equality has $q=1$, $p=1/b$, and $sum_i f_i=1$. Under $Q$ every trace of positive mass hits exactly one cover scope, because the number hit is at least one and has mean one. Under $P$ each $f_i=p$. Every failed positive-mass trace under $P$ therefore hits every cover scope. Fix one such trace and choose one failed coordinate $v_i$ in each $C_i$. If two choices coincide, the common coordinate can fail under $Q$ with positive probability by its observed one-coordinate marginal. This would hit two cover scopes. The choices are thus distinct. If a scope contains both $v_i$ and $v_j$ for $i≠j$, their joint failure has positive $P$-mass, hence positive $Q$-mass, with the same contradiction. The chosen coordinates form the required packing. $square$

#lead[Sliding windows.] Take all consecutive windows of length $k$ on $d$ coordinates, $1≤k≤d$. The window family admits a cover of $b=ceil(d/k)$ windows, using consecutive disjoint blocks of length $k$ and a final window ending at $d$ when a tail remains. The coordinates $1,1+k,…,1+(b-1)k$ form a packing. Thus $W=1-1/b$. When $b=1$, the whole table is measured. For a specific feasible profile on overlapping windows, Dobra and Fienberg give sharp cell bounds from a perfect sequence of clique tables. The upper endpoint is the least clique all-pass mass. The lower is zero or the sum of clique all-pass masses less the sum of separator all-pass masses, whichever is larger @dobra[Theorem 6].

#lead[Supplied marginal values.] Kaski, Mannila and Mohapatra prove NP-hardness for either endpoint of a union probability when feasible intersection probabilities are input. Their hardness already uses intersections of order at most two. In the minimum-endpoint reduction, specified zero pair probabilities constrain support to independent sets. Singleton and pair moments fix the corresponding complete pair tables by inclusion–exclusion. Theorem 1 instead needs a certificate valid against the maximization over all feasible reports for the given locations @kaski[Theorem 2 and §4].

#pagebreak()
= Evaluating a fixed design
#lead[Theorem 2.] Given $H$ and a cover of $b≥2$ scopes, deciding whether $W(H)=1-1/b$ is NP-complete. Hardness holds when the cover partitions $V$ into triples and the remaining scopes are pairs.

#emph[Proof.] By Theorem 1 the certificate lists $b$ different coordinates. Scanning the incidences verifies the packing in polynomial time. For hardness take a graph on $b$ vertices from 3-colorability @garey. Adjoining a disjoint edge preserves colorability and ensures $b≥2$ and at least one edge. Provide a triple of coordinates $(v,1),(v,2),(v,3)$ per vertex. For each edge $u v$ measure the pair $\{(u,c),(v,c)\}$ for each color $c$. A packing of size $b$ picks one color per vertex. A measured pair contains two picks exactly when adjacent vertices have chosen the same color. This gives both directions and uses $3b$ coordinates and three extra pairs per edge. Every scope has size at most three, so the supplied cover even has minimum size. $square$

#lead[Theorem 3 (quantitative gap).] Suppose $H$ consists of a partition into $b≥2$ nonempty parts and $m≥1$ cross-part pairs. If there is no packing of size $b$, then
$ W(H) ≤ 1-1/b - 1/(b(b m+1)). $

#emph[Proof.] For a pair of matching laws use $p,q,f_i$ as in Theorem 1. Let $N$ be the number of hit parts. Under either law its expectation is $sum_i f_i$. Set
$ D = b p - sum_i f_i, quad B = sum_i f_i - q, quad delta = 1-1/b-(q-p). $
Under $P$, $D$ is the expected number of missed parts on failed traces, counting zero on successful traces. Under $Q$, $B$ is the expected number of hit parts beyond the first on failed traces. Both are nonnegative. Direct expansion gives
$ b delta = (b-1)(1-q)+B+D, quad B+D≤b delta. $
Under $P$, failed traces missing a part have total mass at most $D$. On a trace hitting every part, choose any failed coordinate from each. Some measured pair must have both endpoints chosen, since a packing is impossible. Each such pair has the same joint failure probability under $P$ and $Q$. Under $Q$ that event requires at least two active parts, so its probability is at most $B$. Summing these $m$ bounds gives $p≤D+m B≤m b delta$. Meanwhile $q≤b p$ gives $p≥1/b-delta/(b-1)≥1/b-delta$. Combining the two inequalities gives $1/b≤(b m+1)delta$ as claimed. $square$

#lead[Precision.] An estimate of $W$ with additive error strictly less than $1/(2b(b m+1))$ separates the two outcomes of the coloring reduction by comparison with the midpoint. This is an inverse-polynomial accuracy requirement in the explicit input size. For the graph on four mutually adjacent vertices the atom LP gives $W≈0.729730$, below the cover bound $0.75$. Removing one edge restores width $0.75$.

#lead[Two-element parts.] If every part has at most two coordinates, saturation of a given pair design reduces to 2-SAT. A Boolean variable selects the representative of each two-element part, singleton choices are fixed, and each cross-part pair forbids the conjunction of its two endpoint choices.

#pagebreak()
= Choosing additional counters
The input gives mandatory scopes $H_0$, including an explicit partition into $b≥2$ parts, a menu $E$ of additional pair scopes, and an integer budget $k≥0$. Buying $J⊆E$ yields $H_0 union J$. Each pair costs one unit.

#lead[Theorem 4.] Deciding whether some $J$ with $|J|≤k$ achieves $W(H_0 union J)<1-1/b$ is $Sigma^p_2$-complete. Hardness holds with parts of size at most three, only cross-part pairs beyond the partition, and all optional pairs incident to one singleton anchor. The baseline saturates the bound in every instance of the reduction. Each successful choice in these instances achieves at least the improvement in Theorem 3 with $m$ the final number of cross-part pairs.

#emph[Proof.] Guess $J$ and check universally that every choice of one coordinate from each part puts two coordinates together in some mandatory or purchased scope. This predicate takes polynomial time for each choice. Theorem 1 gives membership.

Reduce from Small Unsatisfiable Subset. Given a CNF with clauses $C_1,…,C_r$ and a budget $k$, ask whether at most $k$ of the clauses have unsatisfiable conjunction. This problem is $Sigma^p_2$-complete @liberatore @dehaan[Proposition 3.12].

Retain the variables occurring in the input and include one unused variable if necessary to ensure a variable part. Introduce one private enable bit $e_j$ per clause. The fixed constraints are $not e_j or C_j$. Convert each long disjunction into clauses of size at most three with fresh auxiliary variables. Replacing $a or b or D$ by $(a or b or z) and (not z or D)$ preserves the old disjunction after existentially quantifying $z$. Choose $z$ false if either of the first literals holds and true otherwise. Apply this until every clause fits. An empty original clause becomes the unit clause $not e_j$. The converted constraints therefore preserve, by projection, all satisfying assignments to the original and enable variables.

For every variable, including every auxiliary variable, create a part containing its two truth values. For each converted clause, create a separate part with one coordinate per literal occurrence. Join each occurrence by a mandatory pair to the value of its own variable that falsifies it. A packing of size $b$ selects one value per variable and one true witness per clause. Conversely, every satisfying assignment extends to such a packing by selecting a true occurrence in each clause, once the additional singleton anchor is also selected.

Offer one optional pair per original clause, joining the anchor to the false value of $e_j$. If purchased, the pair forces $e_j$ true in every surviving packing. For a selection $J$ of clause indices, a surviving packing thus satisfies all $C_j$ for $j∈J$. If those selected clauses have a satisfying assignment, set exactly the selected enable bits true, extend through the splitting variables, and choose one witness per converted clause. This constructs a surviving packing. With no purchases, setting all enable bits false is always feasible. By Theorem 1 the budget yields a strict improvement exactly when it buys an unsatisfiable subset. The construction uses a linear number of coordinates and pairs in the explicit CNF length and keeps the budget. Theorem 3 applies to the resulting partition and conflict pairs. $square$

#pagebreak()
= Interpreting width as decision regret
Suppose a shortcut saves $1-t$ if all guards pass and costs $t$ extra otherwise. The ordinary version has zero incremental cost. The price $t∈[0,1]$ is public before the decision. For success rate $a$, the expected gain of specialization is $a-t$. The benchmark chooses the higher-gain action knowing $a$. A compiler observing $y$ knows $a∈[ell,u]$. If $ell<t<u$, specializing with probability $h$ incurs maximum regret $max(h(t-ell),(1-h)(u-t))$. Balancing the two terms gives $(t-ell)(u-t)/(u-ell)$. For prices outside the interval an endpoint-optimal action has zero regret. Maximizing over the price and the profile yields $W(H)/4$, attained at the midpoint of a widest interval. This is the binary minimax-regret calculation under partial identification @cui[§5.3]. Theorems 2–4 therefore apply to the corresponding regret threshold, with one quarter of the width gap.

#lead[A binary recommendation.] A hint recommends one action. Let $R$ be a uniform regret budget for arbitrary hints and $C$ the smallest worst-case regret achievable when the hint recommends an optimal action. Randomness is in the choice of action. For $W=W(H)>0$ the frontier can be parameterized by
$ R=W s^2, quad C=W(1-s)^2, quad 1/2≤s≤1. $
Prediction-restricted adversaries are also studied in zero-sum games @searchgames. For a straddling price let $L$ be the largest regret from obeying the hint and $G$ the largest regret from ignoring it. Their sum is at most $W$. Obey with probability one if $L≤R$ and with probability $R/L$ otherwise. In the second case $(1-R/L)G≤C$ follows from
$ L G ≤ (L+G)((1-s)^2 L+s^2 G) ≤ W((1-s)^2 L+s^2 G), $
since subtracting $L G$ in the first inequality leaves $((1-s)L-s G)^2$. The loss when the hint is wrong is bounded by $R$, and $C≤R$. Conversely use the two ends of a widest interval and recommend specialization at price $ell+s W$. The lower end forces the probability of following to be at most $s$. Ignoring a correct hint at the upper end then costs at least $W(1-s)^2$. The midpoint argument gives the minimum arbitrary-hint budget $W/4$ even if the same hint is always issued. When $W=0$ the regret is zero.

#lead[Compiler interpretation.] Ball and Larus exhibit path profiles sharing the same edge counts and give a method to count acyclic paths. LLVM indirect-call promotion uses value profiles at known call sites @ball @llvm. For a predetermined conjunction, an instrumenter allowed to count that event directly learns its frequency with a single event counter. The hardness result assumes a prescribed menu of scope tables. A compiler application would need a reason to reuse that menu across subsequent queries, a mapping from trace sites to legal joint outcomes, and measurement costs appropriate to the instrumentation. Theorems 1–4 assume exact population tables, arbitrary Boolean traces, and a fixed target. They leave sample noise, changes of workload, placement cost, and performance on programs open.

#pagebreak()
= Verification and provenance
The companion file `ProfileAdvice.lean` checks the cover inequality, a local coupling, the extraction of a packing from local support hypotheses, the color conflict, and the final algebraic step of the gap estimate. It also checks the clause split, the equivalence for clause enables, witness choice, and binary decision inequalities. The expectation and positive-support arguments and the full polynomial reductions, including their input encodings and complexity classifications, have written proofs in this note. `Audit.lean` lists the axioms used by the thirteen accompanying theorems.

The Python checks solve atom LPs for 21 window families and three graph instances. A second formulation uses full cell indicators on four coordinates, comparing 192 combinations of covers and pairs with exhaustive packing search, including overlapping covers. The LPs use floating-point arithmetic. Separate checks enumerate 76 small clause selections against direct Boolean satisfiability and 2,541 exact rational decision parameters. The repository records dependency versions and commands.

This technical note was prepared with machine-assisted mathematical reconstruction, drafting, and verification. It is a mathematical artifact. Compiler implementation, performance measurements, and external peer review remain open.

#v(5pt)
#set text(size: 9.5pt)
#bibliography("references.bib", style: "ieee", title: [References])
