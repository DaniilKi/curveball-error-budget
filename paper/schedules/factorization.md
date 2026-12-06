# Exact time change for ordinary Curveball after deterministic peeling

[Standalone two-page schedule note](candidate-curveball-schedules.pdf) · [Matrix replay including all predetermined schedules at 16 and 17 attempts](check_curveball_split.py).

Current decisions across research tracks.

Daniil Kiselev · 4 December 2026 · research note

Use the uniform unordered-pair, uniform feasible redistribution kernel in the error-budget paper. The pinned upstream proof, Proposition 7.1 on PDF page 15, gives H²≥H for the sum of the pair projections' complements. The project already uses isolated/universal peeling to certify some singleton state spaces. The following argument also applies when many labelled realizations survive.

Delete a degree-zero or full-degree vertex, subtracting one from all remaining degrees for a full-degree deletion. Repeat and retain labels and the deletion list. All removed edges are forced, so restriction and reinsertion are inverse bijections between the original realizations and those of the m-vertex remainder. Let P_n and P_m denote their ordinary kernels. If m≥2 then, under this bijection,

    P_n = (1−α)I + α P_m,     α = binom(m,2)/binom(n,2).

For one deletion, any trade involving the deleted vertex has a singleton feasible allocation: an isolate gets no neighbours, and a universal vertex must take every neighbour exclusive to it. For a pair left behind, the deleted vertex is a common neighbour or absent from both lists. Removing it therefore preserves every trade probability. Iterate this identity; the pair-selection probabilities telescope. The cases m<2 have only one state.

Thus after t original attempts the exact law is the binomial mixture of the laws after j core attempts, j distributed as Binomial(t,α). Every eigenvalue θ becomes 1−α+αθ; in particular the original spectral gap is α times the core gap for a nontrivial state space. Sampling directly on the core changes the time unit and retains the identical target law after reinsertion. Simply substituting m for n in a schedule that still selects pairs from all n labels would be incorrect.

**Exact example from the paper.** For degrees (1,1,1,1,0,0) the core consists of the three labelled perfect matchings on four vertices. Each of the two alternative matchings is reached with probability 1/6 on a core attempt (two pairs and one of two allocations). The diagonal is 2/3. Its two nontrivial eigenvalues are 1/2. In the six-label chain α=2/5, so both eigenvalues become 4/5. Starting anywhere, the respective total-variation distances at t are (2/3)(1/2)^t and (2/3)(4/5)^t. At tolerance 1/100 the exact minimum counts are **7 core attempts** or **19 original attempts**, compared with the published conservative sufficient count of 150 original attempts. The calculation concerns the stated ideal kernel; it makes no claim about an implementation's randomness or independent samples.

Historical priority of the time-change observation has not been checked exhaustively. This is a follow-up to the existing note and upstream bound; the exact kernel identity itself uses only the pair rule.

For exact randomization tests using dependent draws, the name-only reference in the Curveball manuscript resolves to [Besag and Clifford (1989), Generalized Monte Carlo significance tests](https://doi.org/10.1093/biomet/76.4.633). Their rank-test construction is separate from the spectral time change above. The parallel procedure is described in Howes, §3.1.

## Exact factorization across a forced split

Let a graphical labelled simple degree sequence on n vertices have a fixed partition K,I,B, with k=|K|. Assume the observable equality

    sum(deg(v) for v in K) − sum(deg(v) for v in I) = k(k−1)+k|B|.

Writing out edge contributions shows that the deficit from the right side counts twice the missing edges within K, the missing K–B edges, twice the edges within I and the I–B edges. All are nonnegative. Thus K is a clique, I independent, K joined completely to B and I disjoint from B in every realization. The free state consists independently of the allowed bipartite K–I edges with fixed margins and a realization on B after subtracting k from each B degree. This is a labelled Tyshkevich split composition. [Barrus](https://arxiv.org/abs/1503.06073) treats Cartesian products of switch realization graphs; [Erdős, Miklós and Toroczkai](https://arxiv.org/abs/1601.08224) use degree-sequence decomposition and Markov-chain factorization for swap-chain mixing.

Let U=K∪I. Use ordinary all-label Curveball on each induced graph, so a pair draws uniformly from all redistributions preserving the two degrees. Put α=binom(|U|,2)/binom(n,2) and β=binom(|B|,2)/binom(n,2). On the product of the two labelled state spaces the **transition probabilities** satisfy

    P = (1−α−β)Id + α(P_U ⊗ Id) + β(Id ⊗ P_B).

Indeed for a pair crossing U and B, the two neighbour lists outside the pair are nested, hence the redistribution is forced. For a pair in B, outside neighbours are identical. For two vertices on the same side of the split in U, their B neighbours are identical as well. For a mixed K–I pair the lists are nested both with and without B. These cases give the stated kernel including all holding probabilities. A block of fewer than two vertices has weight zero.

Taking tensor products of eigenvectors gives eigenvalues 1−α(1−s)−β(1−t) for factor eigenvalues s,t. On a nonsingleton space the spectral gap is the smaller of the weighted factor gaps after omitting singleton factors. Iterating disjoint forced splits gives the minimum of binom(block size,2)/binom(n,2) times the corresponding nontrivial block gaps. This concerns the stated uniform-pair kernel. Comparison with earlier references establishes the provenance of the decomposition, while priority for the particular Curveball identity remains unverified.

For degrees (6,6,1,1,3,3,3,3), the sets of sizes 2,2,4 give the equality 12−2=2+8. There are no isolated or universal vertices. The split block has two matching choices and its four-label kernel flips with probability 1/6 (two of six pairs, each with a half chance to flip), giving gap 1/3. The remaining four vertices form a perfect matching with gap 1/2. Both weights are 3/14, so the eight-label gap is 1/14. The [exact checker](check_curveball_split.py) independently enumerates the six labelled graphs, groups all feasible trades for each of the 28 pairs, and finds eigenvalues 1, 13/14, 25/28, 23/28 with multiplicities 1,1,2,2.

**Optimal block selection for a modified sampler.** Suppose the forced split gives nontrivial uniform-pair block kernels of gaps g_i>0. At each independent attempted update select one such block i with fixed probability p_i and perform its ordinary update there. Each kernel preserves its own uniform law, so the product law is stationary. The tensor eigenvalue formula gives gap min_i p_i g_i. If this minimum is t then 1=Σp_i≥t Σ1/g_i. The unique optimum is p_i=(1/g_i)/(Σ1/g_j) with gap 1/(Σ1/g_i). For the six-state example the optimal probabilities are 3/5 on the split block and 2/5 on the perfect matchings, giving gap 1/5 per block attempt. The ordinary eight-label chain remains at 1/14 per all-label attempt. This optimization assumes equal cost per attempt and known factor gaps. It compares spectral gaps, not elapsed time or exact mixing times.

## Exact mixing times for the six-state forced split

From any one of the six states the ordinary eight-label kernel first reaches total-variation distance 1/100 in **53 attempts**. Among samplers choosing one whole block independently on each attempt with a fixed probability, the best possible first time is **19 attempts**. Choosing the split block with probability 3/5 attains it.

For the two block coordinates write x=1 if the two-state coordinate matches its starting state and x=−1 otherwise. Write y=2 if the three-state coordinate matches and y=−1 otherwise. The probability of a particular state after t steps is (1+xA+yB+xyC)/6. Indeed at time zero (1+x)(1+y)/6 is its point mass. The three nonconstant summands are eigenfunctions from the two individual blocks and their product. For the ordinary kernel A=(13/14)^t, B=(25/28)^t and C=(23/28)^t. Sum half the absolute deviations over the six states. At 52 and 53 the signs agree with x and the distances are exactly (13/14)^52/2 > 1/100 and (13/14)^53/2 < 1/100. Distance contracts at every Markov step.

For block probability p the three bases are 1−p/3, (1+p)/2 and (3+p)/6. At p=3/5 and t=19 the total variation is (2/3)(4/5)^19 < 1/100, as the signs agree with y. To rule out every fixed probability at time 18 use the two marginal distances A/2 and 2B/3. If p≤117/200 the first is at least (161/200)^18/2 > 1/100. If p≥117/200 the second is at least (2/3)(317/400)^18 > 1/100. This lower bound covers the continuum of probabilities. The [exact checker](check_curveball_split.py) compares the ordinary chain against powers of its independently enumerated matrix.


## Fixed schedules reach one percent in exactly 17 attempts

For the same six-state split, consider a deterministic list of block updates chosen before the walk begins. Its optimal first time is 17 attempts from every initial state. Ten updates of the two-state block and seven of the three-state block suffice, in any order. The ordinary chain needs 53 attempts and the best independent, constant-probability block choice needs 19, as proved above.

Indeed the block kernels commute and act on separate factors. With $a$ and $b$ updates the displayed six-state formula holds with $A=(2/3)^a$, $B=(1/2)^b$, $C=AB$. To reach distance $1/100$ each marginal must reach it. Their distances $A/2$ and $2B/3$ require $a\ge10$ and $b\ge7$, giving the lower bound. At $(10,7)$, $A>2B/(1+2B)$ and $A>B/(1-B)$, so the signs of $xA+yB+xyAB$ agree with $x$ in all six states. The distance is exactly $A/2=512/59049<1/100$. This proves optimality among predetermined deterministic schedules. State-dependent or randomized correlated schedules are separate questions.
