---
title: "Exact time changes for Curveball shuffles: forced vertices and two-hub blocks"
subtitle: "Companion note to the Curveball schedules note, for specialist review"
author: "Daniil Kiselev"
date: "6 December 2026"
---

**Abstract.** We study the ordinary undirected Curveball chain: pick a uniform pair of vertices, then redistribute their exclusive neighbours uniformly. (i) If a degree sequence has vertices of degree $0$ or $n-1$, deleting them leaves a smaller chain and the original kernel is exactly $(1-\alpha)\,\mathrm{Id}+\alpha P_{\mathrm{core}}$ with $\alpha=\binom m2/\binom n2$. After $t$ attempts the law is therefore the core law at a Binomial$(t,\alpha)$ time, every eigenvalue $\theta$ becomes $1-\alpha+\alpha\theta$, and the spectral gap is $\alpha$ times the core gap. (ii) For ordered compositions of two-hub blocks the kernel factorises over blocks and the spectral gap is exactly (smallest block size)$/(n(n-1))$; one block of $t+2$ vertices has gap $1/(t+1)$ whatever the hub split. (iii) A worked example on eleven labels has $18$ states, gap $1/22$, and first reaches total variation $1/100$ from every start after $92$ attempts. The six-graph comparison $53,19,17$ of the schedules note is kept and placed in this frame. Every identity was rebuilt by exact rational computation, independently of the first derivation.

# 1. Setting

Vertices are $V=\{1,\dots,n\}$; graphs are labelled, simple and undirected. For a graphical vector $d$ let $\Omega_d$ be the set of graphs with degree vector $d$ and $\pi_d$ the uniform law on it. For $G\in\Omega_d$ and a pair $\{i,j\}$ write $N_i,N_j$ for the neighbourhoods outside the pair, $C=N_i\cap N_j$, $E=N_i\triangle N_j$ and $s=|N_i\setminus N_j|$. The **pair update** keeps every edge except those from $i,j$ to $E$, and gives $i$ a uniformly chosen $s$-subset of $E$ and $j$ the rest (the current assignment is one of the $\binom{|E|}{s}$ choices). Call this operator $Q_{ij}$. The **ordinary Curveball kernel** is
$$P_d=\binom n2^{-1}\sum_{\{i,j\}}Q_{ij},$$
one *attempt* being one uniform unordered pair of all $n$ labels followed by its update, whether or not the graph changes. Equivalently $Q_{ij}$ averages over the *fibre* of $G$: the graphs in $\Omega_d$ that agree with $G$ away from $i,j$, on the edge $ij$, and on $N_i\cap N_j$ and $N_i\cup N_j$. Each $Q_{ij}$ is a symmetric orthogonal projection, so $P_d$ is symmetric, positive semidefinite, with stationary law $\pi_d$ and eigenvalues in $[0,1]$. The spectral gap is $1-\theta_2$.

**Lemma 0 (nested lists).** If $N_i\subseteq N_j$ or $N_j\subseteq N_i$ then $Q_{ij}$ is the identity on that graph.

*Proof.* Then $s=0$ or $s=|E|$, and $\binom{|E|}{s}=1$. $\square$

# 2. Forced vertices: an exact time change

**Theorem 1.** Let $d$ be graphical on $n$ vertices and let $v$ have $d_v=0$ or $d_v=n-1$. Let $d'$ be the vector on $V\setminus\{v\}$ obtained by deleting $d_v$, and subtracting $1$ from every other entry when $d_v=n-1$. Suppose $n\ge3$. Then $G\mapsto G-v$ is a bijection $\Omega_d\to\Omega_{d'}$, and under it
$$P_d=(1-\alpha)\,\mathrm{Id}+\alpha\,P_{d'},\qquad \alpha=\binom{n-1}2\Big/\binom n2=\frac{n-2}{n}.$$

*Proof.* In every realization $v$ is adjacent to nobody (resp. to everybody), so the edges at $v$ are forced; restriction and reinsertion are inverse. For a pair $\{i,j\}\not\ni v$, the vertex $v$ lies in both outside neighbourhoods or in neither, so it belongs to $C$ or to no set, never to $E$. Hence $Q_{ij}$ on $G$ corresponds exactly to $Q_{ij}$ on $G-v$ (same $E$, same $s$). For a pair $\{v,j\}$ with $d_v=0$ we have $N_v=\emptyset$, and with $d_v=n-1$ we have $N_j\subseteq N_v=V\setminus\{v,j\}$; both are nested, so $Q_{vj}=\mathrm{Id}$ by Lemma 0. There are $n-1$ such pairs and $\binom{n-1}2$ others, so $P_d=\binom n2^{-1}\big[(n-1)\mathrm{Id}+\binom{n-1}2P_{d'}\big]$. $\square$

Delete forced vertices one after another until none is left; call the remaining $m$ vertices the **core** (a deleted vertex may be of degree $0$ or full only after earlier deletions, and the order does not matter for the result). Since $(1-\alpha_1)\mathrm{Id}+\alpha_1[(1-\alpha_2)\mathrm{Id}+\alpha_2P]=(1-\alpha_1\alpha_2)\mathrm{Id}+\alpha_1\alpha_2P$ and $\prod\binom{k-1}2/\binom k2=\binom m2/\binom n2$, the factors telescope. If $m\le1$ the space has one point.

**Corollary 2 (exact binomial time change).** With $m\ge2$ and $\alpha=\binom m2/\binom n2$, for every $t\ge0$
$$P_d^{\,t}=\sum_{j=0}^t\binom tj\alpha^j(1-\alpha)^{t-j}\,P_{\mathrm{core}}^{\,j}.$$
So the law after $t$ attempts on all $n$ labels equals the core law after $J$ core attempts, $J\sim\mathrm{Binomial}(t,\alpha)$ independent of the core walk. Consequently: (a) each eigenvalue $\theta$ of $P_{\mathrm{core}}$ becomes $1-\alpha+\alpha\theta$ with the same multiplicity, and when $|\Omega_d|>1$ the spectral gap of $P_d$ is $\alpha$ times the core gap; (b) total variation from any start obeys $\|P_d^t(x,\cdot)-\pi\|\le \mathbb E\,\|P_{\mathrm{core}}^J(x,\cdot)-\pi\|$, by convexity and independence. (Equality is not claimed in general; in the example below the distance is computed exactly.)

*Proof.* The two kernels commute (one is a polynomial in the other), so the binomial theorem applies; (a) is the spectral mapping of $\theta\mapsto1-\alpha+\alpha\theta$. $\square$

**Remark.** Running the core chain alone, at its own clock, has the same target law after reinsertion and saves the factor $\binom n2/\binom m2$ per attempt. A schedule written for $m$ vertices must not be applied to a sampler that still draws pairs from all $n$ labels; the clocks differ by exactly the binomial change above.

**Example (degrees $(1,1,1,1,0,0)$).** The two degree-$0$ vertices are deleted, leaving the three perfect matchings of $K_4$ and $\alpha=6/15=2/5$. A core attempt moves to each other matching with probability $1/6$ (two pairs of the six, each with a half chance to switch) and stays with probability $2/3$; the nontrivial eigenvalue is $1/2$ twice. With $\theta$ the nontrivial eigenvalue, the law from any matching is $(1/3+2\theta^t/3,\ 1/3-\theta^t/3,\ 1/3-\theta^t/3)$, so total variation is $\tfrac23\theta^t$. On six labels $\theta=1-\alpha+\alpha/2=4/5$. Hence the least $t$ with distance $\le1/100$ is $7$ core attempts (since $\tfrac23 2^{-7}<\tfrac1{100}<\tfrac23 2^{-6}$) and $19$ attempts on six labels (since $\tfrac23(4/5)^{19}<\tfrac1{100}<\tfrac23(4/5)^{18}$). The package README gives the conservative sufficient planner count $150$ for this input; we do not alter it.

# 3. Forced splits and two-hub blocks

**Lemma 3 (split).** Let $V=K\sqcup I\sqcup B$, $k=|K|$, $U=K\cup I$, and suppose
$$\sum_{v\in K}d_v-\sum_{v\in I}d_v=k(k-1)+k|B|.$$
Then in every realization $K$ is a clique, $I$ is independent, $K$ is joined to all of $B$, and $I$ has no neighbour in $B$. Realizations correspond bijectively to pairs $(G_U,G_B)\in\Omega_{d_U}\times\Omega_{d_B}$, where $d_U=(d_v-|B|)_{v\in K}\cup(d_v)_{v\in I}$ and $d_B=(d_v-k)_{v\in B}$. If $|U|,|B|\ge2$, with $\alpha=\binom{|U|}2/\binom n2$ and $\beta=\binom{|B|}2/\binom n2$,
$$P_d=(1-\alpha-\beta)\,\mathrm{Id}+\alpha\,P_{d_U}\otimes\mathrm{Id}+\beta\,\mathrm{Id}\otimes P_{d_B}.$$

*Proof.* Counting edge ends, $\sum_Kd-\sum_Id=2e(K)+e(K,B)-2e(I)-e(I,B)$, which is at most $k(k-1)+k|B|$ with equality exactly in the stated configuration. The product description follows because the forced edges are determined and any $(G_U,G_B)$ gives a valid realization. For the kernel, take a pair $\{i,j\}$.

* Both in $B$: both neighbourhoods contain all of $K$ and no vertex of $I$; the part in $K$ is common, so $Q_{ij}$ acts on $G_B$ alone as in $P_{d_B}$.
* Both in $U$, same class ($K$ or $I$): their $B$-neighbours coincide (all of $B$, or none), so $Q_{ij}$ acts on $G_U$ alone. One in $K$, one in $I$ (say $i\in K,j\in I$): $N_j\subseteq K\setminus\{i\}\subseteq N_i$, nested, so $Q_{ij}=\mathrm{Id}$ in $G$ and in $G_U$.
* $i\in U$, $j\in B$: if $i\in K$ then $N_j\subseteq (K\setminus\{i\})\cup(B\setminus\{j\})\subseteq N_i$; if $i\in I$ then $N_i\subseteq K\subseteq N_j$. Nested, so $Q_{ij}=\mathrm{Id}$.

Summing the pair operators gives the identity, the number of identity pairs being the remainder. $\square$

The tensor factors $P_{d_U}\otimes\mathrm{Id}$ and $\mathrm{Id}\otimes P_{d_B}$ are commuting symmetric operators, so $P_d$ has eigenvalue $1-\alpha(1-s)-\beta(1-s')$ for each pair of eigenvalues $s,s'$ of the factors.

**Two-hub blocks.** A **block** $(t,p)$ with $t\ge2$, $1\le p\le t-1$ consists of two hubs and $t$ leaves; its realization has hub degrees $p+1$ and $t-p+1$ and leaf degrees $1$. By the counting in the proof of Lemma 3 with $K$ the hubs, $I$ the leaves and $B=\emptyset$, the sum difference is $(t+2)-t=2=k(k-1)$, so the hubs are adjacent, no leaf pairs are adjacent, and each leaf hangs on one hub; a state is the $p$-subset $S$ of leaves attached to the first hub. An **ordered composition** of blocks $(t_1,p_1),\dots,(t_r,p_r)$ has $n=\sum(t_b+2)$ vertices, joins both hubs of each block to every vertex of all later blocks and adds no other edges between blocks. Its degrees are hubs $p_b+1+L_b+2(b-1)$ and $t_b-p_b+1+L_b+2(b-1)$, leaves $1+2(b-1)$, where $L_b$ is the number of vertices in later blocks. Applying Lemma 3 with $K,I$ the first block's hubs and leaves gives $2+2|B|=k(k-1)+k|B|$, and the remainder is again a composition, so induction shows $\Omega_d\cong\prod_b\{p_b\text{-subsets of }[t_b]\}$.

**Lemma 4 (one block).** Let $N=\binom{t+2}2$ and let $Q$ be the ordinary kernel of one block $(t,p)$. Let $J$ be averaging over all $p$-subsets. The eigenvalues of $Q$ are $1$ (once) and, for $1\le j\le\min(p,t-p)$, $1-a(t,j)/N$ with
$$a(t,j)=1+\frac{j(t+1-j)}2,\qquad\text{multiplicity }\binom tj-\binom t{j-1}.$$
In particular the smallest positive $a$ is $a(t,1)=(t+2)/2$, and the spectral gap is $1/(t+1)$ for every $p$.

*Proof.* Pair $\{h_1,h_2\}$ of hubs: neighbour lists are $S$ and its complement, all leaves exclusive, so the pair redraws the subset uniformly: operator $J$. Pair of a hub and a leaf (there are $2t$): the leaf's list is contained in the hub's, so $Q=\mathrm{Id}$. Pair of leaves $\ell,\ell'$: both on the same hub give common neighbours and $\mathrm{Id}$; on different hubs they exchange with probability $1/2$. Writing $\tau_{\ell\ell'}$ for the transposition acting on subsets, in all cases the operator is $(\mathrm{Id}+\tau_{\ell\ell'})/2$. Hence
$$NQ=J+2t\,\mathrm{Id}+\tfrac12\binom t2\mathrm{Id}+\tfrac12\sum_{\ell<\ell'}\tau_{\ell\ell'}.$$
For each subset, exactly $p(t-p)$ transpositions move it, to its Johnson-graph neighbours (one transposition per neighbour), so $\sum\tau=A+(\binom t2-p(t-p))\mathrm{Id}$ with $A$ the adjacency operator of the Johnson graph $J(t,p)$. Its eigenvalues are $(p-j)(t-p-j)-j$ with multiplicity $\binom tj-\binom t{j-1}$, $0\le j\le\min(p,t-p)$ (Johnson scheme; see Brouwer and Haemers, *Spectra of Graphs*, Section 1.1.9 and Godsil and Royle, *Algebraic Graph Theory*, Section 6.5). $J$ equals $1$ on the $j=0$ space and $0$ on the others. For $j\ge1$, $N\theta=2t+\binom t2+\tfrac12[(p-j)(t-p-j)-j-p(t-p)]=2t+\binom t2-\tfrac12 j(t+1-j)$, so $N-N\theta=1+\tfrac12 j(t+1-j)=a(t,j)$, and $j=0$ gives $\theta=1$. For $1\le j\le t/2$ the quantity $a$ is increasing in $j$. $\square$

**Theorem 5 (exact spectrum and gap).** For an ordered composition of blocks as above, with $n=\sum_b(t_b+2)$ and $w_b=\binom{t_b+2}2/\binom n2$,
$$P_d=\Big(1-\sum_bw_b\Big)\mathrm{Id}+\sum_bw_b\,Q_b,$$
where $Q_b$ is the single-block kernel of Lemma 4 acting on the $b$-th coordinate. The eigenvalues are
$$1-\binom n2^{-1}\sum_{b=1}^r a(t_b,j_b),\qquad 0\le j_b\le\min(p_b,t_b-p_b),\ a(t,0)=0,$$
with multiplicity $\prod_b\big[\binom{t_b}{j_b}-\binom{t_b}{j_b-1}\big]$ (adding when values coincide). The spectral gap is
$$\boxed{\ \frac{\min_b(t_b+2)}{n(n-1)}\ }$$
For $r=1$ it is $1/(t+1)$, independent of $p$.

*Proof.* Apply Lemma 3 with $U$ the first block and $B$ the rest, and induct: $\beta\cdot\binom{n_B}2^{-1}\binom{t_b+2}2=w_b$ for the later blocks. Lemma 4 gives the eigenvalues of each $w_b(\mathrm{Id}-Q_b)$ as $a(t_b,j)/\binom n2$; they act on different tensor factors and add. The smallest positive sum is $\min_ba(t_b,1)/\binom n2=\min_b\frac{t_b+2}2\cdot\frac2{n(n-1)}$. $\square$

**Example (eleven labels).** Take blocks $(4,2),(3,1)$. The degrees are $(8,8,5,4,3,3,3,1,1,1,1)$. The first block's check is $16-4=2+2\cdot5$; after its removal the second block has $5-3=2$ with $B=\emptyset$. There are $6\cdot3=18$ labelled graphs and $55$ pairs. Here $w_1=15/55$, $w_2=10/55$, and the nontrivial $a$ values are $3,4$ (multiplicities $3,2$) for the first block and $5/2$ (multiplicity $2$) for the second. The spectrum is

| eigenvalue | $1$ | $21/22$ | $52/55$ | $51/55$ | $9/10$ | $97/110$ |
|---|---:|---:|---:|---:|---:|---:|
| multiplicity | 1 | 2 | 3 | 2 | 6 | 4 |

so the gap is $1/22=\min(6,5)/110$. Permuting the leaves within a block is a symmetry of the kernel that acts transitively on states, so total variation is the same from every start. Exact powers of the $18\times18$ rational matrix give distances $0.010286970423$ at $t=91$ and $0.009796115403$ at $t=92$ (to the digits shown, compared with $1/100$ exactly): the first time within $1/100$ of uniform is **92 attempts**, from every initial graph.

**Checked cases.** Beyond the eleven-label example, the following were enumerated and their spectra and gaps agree with Theorem 5 (all gaps are also at least $2/\binom n2$):

| blocks | $n$ | states | gap |
|---|---:|---:|---|
| $(2,1)$ | 4 | 2 | $1/3$ |
| $(3,1)$ | 5 | 3 | $1/4$ |
| $(4,2)$ | 6 | 6 | $1/5$ |
| $(4,1)$ | 6 | 4 | $1/5$ |
| $(5,2)$ | 7 | 10 | $1/6$ |
| $(2,1),(2,1)$ | 8 | 4 | $1/14$ |
| $(2,1),(3,1)$ | 9 | 6 | $1/18$ |
| $(3,1),(2,1)$ | 9 | 6 | $1/18$ |
| $(3,1),(3,1)$ | 10 | 9 | $1/18$ |
| $(4,2),(2,1)$ | 10 | 12 | $2/45$ |

# 4. The six-graph comparison $53,19,17$ in this frame

The degrees $(6,6,1,1,3,3,3,3)$ of the [schedules note](candidate-curveball-schedules.pdf) are an instance of Lemma 3 with $K$ the two $6$'s, $I$ the two $1$'s and $B$ the four $3$'s: $12-2=10=2\cdot1+2\cdot4$. The factors are the block $(2,1)$ (degrees $(2,2,1,1)$, two states, kernel gap $1/3$) and a perfect matching problem on four vertices ($d_B=(1,1,1,1)$, three states, gap $1/2$), with $\alpha=\beta=3/14$. By the eigenvalue rule the nontrivial eigenvalues are $13/14,\ 25/28,\ 23/28$, and the gap is $\alpha/3=1/14$. The one-percent counts, **53** ordinary attempts, **19** with the best fixed block probability and **17** with the best predetermined schedule, are those of that note; we re-derived them from the rational matrices (first times from every start, all $p$ on a grid of step $1/200$ plus the two-marginal argument for the continuum, and every block count at times $16$ and $17$). Their meaning is unchanged: they compare three specified update rules on one degree sequence.

# 5. What is known

* **The chain.** Strona et al. (2014) introduced the Curveball algorithm for binary matrices with fixed margins; Carstens (2015) proved that it samples uniformly; Verhelst (2008) discovered closely related algorithms independently and made the change from switches to trades (as reported by Carstens, Berger and Strona, which we read; we did not re-read Verhelst); Carstens, Berger and Strona extended the trade to simple undirected and directed graphs, which is the pair update used here.
* **Mixing bounds.** Carstens and Kleer (2018) proved, through a Johnson-graph decomposition of the Kannan--Tetali--Vempala switch chain, that Curveball on binary matrices with fixed margins (and, with forbidden entries, directed graphs) is rapidly mixing whenever a switch chain is; their abstract does not treat undirected graphs. The same Johnson-scheme spectrum enters Lemma 4. Fu, Qin and Wang (2026) prove a spectral gap of at least $\binom m2^{-1}\binom n2^{-1}$ for the lazy bipartite swap chain on all margins and a gap bound for the row-pair Curveball chain. For undirected graphs the OpenAI preprint of 25 September 2026 proves polynomial mixing of the switch chain for every graphical degree sequence; its Proposition 7.1 (PDF page 15) is the pair-resampling inequality $H^2\succeq H$ used in the error-budget note. Short (2026, Zenodo preprint, not peer reviewed, with a claimed Lean check we did not inspect) states a Curveball gap of at least $2/\binom n2$ for every graphical sequence on $n\ge4$ vertices with more than one realization, tight for sequences with two realizations. Our exact gaps all satisfy this bound (we checked it on the peelable sequences with $4\le n\le6$ and on the table above); the block $(2,1)$ on four vertices attains it. We do not use or verify Short's theorem.
* **Structure.** Tyshkevich proved the decomposition of graphic sequences into split-composition components; Barrus studied Cartesian products of switch realization graphs; Erdős, Miklós and Toroczkai used degree-sequence decomposition and product structure for switch-chain mixing. Besag and Clifford (1989) and Howes (survey) treat exact tests from dependent draws, separate from the spectral statements here.
* **Not found.** We have not found in the literature the exact Binomial time change for forced vertices, the exact spectrum and gap of two-hub compositions, or the eleven-label example. Priority has not been checked exhaustively, and a specialist may know of such statements.

# 6. Status and scope

*Hand proofs.* Lemma 0, Theorem 1, Corollary 2, Lemma 3, Lemma 4 and Theorem 5 are proved above by hand, using only the stated pair rule and the Johnson-scheme spectrum cited. *Exact computations.* The following were verified by exact rational arithmetic with an independent enumerator and kernel written for this note (script `rebuild_curveball.py`, which prints PASS): the identity $P_d=(1-\alpha)\mathrm{Id}+\alpha P_{\mathrm{core}}$, the spectrum map, the gap scaling and the binomial mixture for $t\in\{1,2,3,5\}$ on every graphical sequence with a forced vertex for $n\le6$ (96 sequences, 36 with more than one state); the example $(1,1,1,1,0,0)$ with its $7$ and $19$ attempts; the kernel factorization of Lemma 3 entrywise on six split sequences; the spectrum and gap of Theorem 5 on ten compositions; the eleven-label spectrum, $18$ states and $92$ attempts; and the $53,19,17$ comparison. These are computations at finitely many cases and do not by themselves prove the general statements, which rest on the hand proofs. Nothing is Lean-checked. *Scope.* All results concern the ordinary kernel with uniform unordered pairs over all $n$ labels, labelled simple undirected graphs, discrete time, total variation measured from a fixed start; they say nothing about an implementation's randomness, wall-clock time, other trade rules or the Global Curveball variant. Hand-derived claims were first obtained by earlier agents (OpenAI Codex, and Claude on 5 December 2026) and rebuilt here by a separate Claude agent; the review so far is internal, by AI research agents directed by the author, and no outside specialist has reviewed it. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author. Historical priority is open.

# References

* M. Barrus, Cartesian products of switch realization graphs, [arXiv:1503.06073](https://arxiv.org/abs/1503.06073).
* J. Besag and P. Clifford, Generalized Monte Carlo significance tests, Biometrika 76 (1989), [doi:10.1093/biomet/76.4.633](https://doi.org/10.1093/biomet/76.4.633).
* C. J. Carstens, Proof of uniform sampling of binary matrices with fixed row sums and column sums for the fast Curveball algorithm, Phys. Rev. E 91 (2015), 042812, [doi:10.1103/PhysRevE.91.042812](https://doi.org/10.1103/PhysRevE.91.042812).
* C. J. Carstens, A. Berger and G. Strona, A unifying framework for fast randomization of ecological networks with fixed (node) degrees, [arXiv:1609.05137](https://arxiv.org/abs/1609.05137).
* C. J. Carstens and P. Kleer, Speeding up switch Markov chains for sampling bipartite graphs with given degree sequence, APPROX/RANDOM 2018, [doi:10.4230/LIPIcs.APPROX-RANDOM.2018.36](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2018.36); and Comparing the switch and Curveball Markov chains for sampling binary matrices with fixed marginals, [arXiv:1709.07290](https://arxiv.org/abs/1709.07290).
* P. Erdős, I. Miklós and Z. Toroczkai, New classes of degree sequences with fast mixing swap Markov chain sampling, [arXiv:1601.08224](https://arxiv.org/abs/1601.08224).
* W. Fu, Q. Qin and G. Wang, Spectral gap for the binary fixed-margin swap chain, [arXiv:2606.22636](https://arxiv.org/abs/2606.22636).
* M. Howes, Markov chain Monte Carlo significance tests, [arXiv:2310.04924](https://arxiv.org/abs/2310.04924).
* R. Kannan, P. Tetali and S. Vempala, Simple Markov-chain algorithms for generating bipartite graphs and tournaments, Random Structures and Algorithms 14 (1999).
* OpenAI, Polynomial mixing of the switch chain for every graphical degree sequence, 25 September 2026 (repository `openai/math`, preprints).
* M. T. Short, Sharp spectral gaps for the switch and Curveball chains on every graphical degree sequence, Zenodo 2026, [doi:10.5281/zenodo.23295359](https://doi.org/10.5281/zenodo.23295359) (not peer reviewed).
* G. Strona, D. Nappo, F. Boccacci, S. Fattorini and J. San-Miguel-Ayanz, A fast and unbiased procedure to randomize ecological binary matrices with fixed row and column totals, Nature Communications 5 (2014), 4114, [doi:10.1038/ncomms5114](https://doi.org/10.1038/ncomms5114).
* R. I. Tyshkevich, Decomposition of graphical sequences and unigraphs, Discrete Mathematics 220 (2000), [doi:10.1016/S0012-365X(99)00381-7](https://doi.org/10.1016/S0012-365X(99)00381-7).
* N. D. Verhelst, An efficient MCMC algorithm to sample binary matrices with fixed marginals, Psychometrika 73 (2008), 705--728.
* A. E. Brouwer and W. H. Haemers, Spectra of Graphs, Springer 2012; C. Godsil and G. Royle, Algebraic Graph Theory, Springer 2001.
