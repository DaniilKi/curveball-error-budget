# Seventeen block updates for a six-state Curveball shuffle

Working note for review · 5 December 2026

How many random trades does a graph shuffle need before its output is within one percent of uniform? For the labelled simple degree sequence $(6,6,1,1,3,3,3,3)$, the answer changes from 53 to 19 to 17 depending on how a pair of vertices is selected. All counts start from a specified graph and use total-variation distance. Each attempted update counts once, including a trade that changes nothing.

| Update rule | Least attempts |
|---|---:|
| Uniform pair from all eight vertices | 53 |
| Independent fixed-probability choice of block, then uniform pair within it | 19 |
| Predetermined list of blocks, then uniform pair within each selected block | 17 |

## Why the shuffle splits

A trade keeps the edge between the selected vertices and their common neighbours. It redistributes their exclusive neighbours uniformly over all allocations preserving both degrees. Partition the vertices in the order displayed into sets $K,I,B$ of sizes two, two and four. The degree sum on $K$ minus the degree sum on $I$ is $12-2=10$. This is the maximum possible: it counts twice the edges inside $K$, plus edges from $K$ to $B$, minus twice the edges inside $I$ and minus edges from $I$ to $B$. Thus $K$ is a clique joined to all of $B$, and $I$ is independent and disjoint from $B$. The free edges form a perfect matching from $K$ to $I$ and a perfect matching on $B$. These give two and three choices independently.

Write $L,R$ for the four-vertex uniform-pair updates in the two blocks. A cross-block trade has nested neighbour lists and leaves the graph fixed. Each within-block choice has probability $6/28$ in the ordinary shuffle. On the two-state factor a trade flips the matching with probability $1/6$. On the three-state factor each alternative is reached with probability $1/6$. The respective nonconstant eigenvalues are $2/3$ and $1/2$. All six starting states are equivalent by relabelling.

## Exact finite-time distances

For a target state put $u=1$ if its first coordinate agrees with the start and $u=-1$ otherwise. Put $v=2$ if its second coordinate agrees and $v=-1$ otherwise. Its probability is
$$[1+uA+vB+uvC]/6.$$
At time zero this is the point mass. The three nonconstant terms are eigenfunctions for each update rule. Total variation is the sum of $|uA+vB+uvC|/12$ over the six states, where $v=-1$ has multiplicity two.

For the ordinary shuffle the three factors at time $t$ are $(13/14)^t,(25/28)^t,(23/28)^t$. At $t=52,53$ the signs agree with $u$, giving distance $(13/14)^t/2$. It crosses $1/100$ strictly between these two times. Markov updates contract distance to stationarity.

If the first block is selected independently with probability $p$, the bases become $1-p/3,(1+p)/2,(3+p)/6$. At $p=3/5$, time 19 gives distance $(2/3)(4/5)^{19}<1/100$. At time 18, for $p\le117/200$ the first marginal distance is at least $(161/200)^{18}/2>1/100$. For $p\ge117/200$ the second is at least $(2/3)(317/400)^{18}>1/100$. This covers every fixed probability.

For a predetermined schedule with $a$ left and $b$ right attempts, the updates commute. Now $A=(2/3)^a$, $B=(1/2)^b$ and $C=AB$. The marginal distances $A/2$ and $2B/3$ require at least ten left and seven right attempts. At $(10,7)$ substitution in the six-state formula gives $512/59049<1/100$. This proves the lower bound and attains it, in any order. The within-block trades are still random.

## Scope and reproducibility

These counts compare the three specified rules on one degree sequence. State-dependent choices, correlated random schedules and wall-clock efficiency require separate analysis. The [exact checker](check_curveball_split.py) enumerates the graphs, all feasible pair redistributions, all six initial states for predetermined schedules and every block count at times 16 and 17. The [longer project note](factorization.md) also proves a general factorization and treats deterministic vertices. Related antecedents include [Barrus on realization graphs](https://arxiv.org/abs/1503.06073) and [Erdős, Miklós and Toroczkai on degree-sequence decompositions](https://arxiv.org/abs/1601.08224). Historical priority for this exact finite-time comparison remains open. The exact time change for forced vertices, the spectral gap of two-hub block compositions and an eleven-label example (gap $1/22$, $92$ attempts) are proved and independently rebuilt in the companion note [Exact time changes for Curveball shuffles](exact-time-changes.pdf), which also records what the Curveball mixing literature proves. This note's counts are unchanged.
