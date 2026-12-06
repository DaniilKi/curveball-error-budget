"""Round 2: forced vertices in the DIRECTED Curveball chain (Carstens-Berger-Strona, arXiv:1609.05137v3, Section 2.1).
Digraphs without loops or multiple arcs on n labelled vertices, degree vector = (out_i, in_i).  Pair update for the
unordered pair {i,j}: A_i, A_j out-neighbour sets; A_{i-j} = A_i \\ (A_j u {j}), A_{j-i} = A_j \\ (A_i u {i}); E = their union,
s = |A_{i-j}|; i receives a uniform s-subset of E and j the rest (current assignment included).  P = uniform unordered pair.
Claim checked: if vertex v has out-degree in {0, n-1} AND in-degree in {0, n-1}, then deleting v is a bijection
Omega_d -> Omega_d' and P_d = (1-alpha) Id + alpha P_core with alpha = C(n-1,2)/C(n,2) = (n-2)/n (proof = proof of
Theorem 1: every pair containing v is nested, every other pair treats v as common or absent).  Control:
a vertex with only one of out-/in-degree extreme need not give this identity (the count below only records how often v is exchanged in some pair update;
the referee's round-2 enumeration, r2_directed_one.py, shows the identity can hold when the other arcs at v are forced).
Exact arithmetic (fractions).  Parameters printed.  Ends with PASS/FAIL."""
import sys, itertools
from fractions import Fraction
from math import comb

def digraphs(n):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for mask in range(1 << len(pairs)):
        out = [0] * n
        for k, (i, j) in enumerate(pairs):
            if (mask >> k) & 1:
                out[i] |= 1 << j
        yield tuple(out)

def degs(g, n):
    ind = [0] * n
    for i in range(n):
        for j in range(n):
            if (g[i] >> j) & 1:
                ind[j] += 1
    return tuple((bin(g[i]).count('1'), ind[i]) for i in range(n))

def bitlist(x):
    return [b for b in range(x.bit_length()) if (x >> b) & 1]

def kernel(states, n):
    idx = {g: k for k, g in enumerate(states)}
    N = len(states)
    P = [[Fraction(0)] * N for _ in range(N)]
    npairs = comb(n, 2)
    for g in states:
        a = idx[g]
        for i in range(n):
            for j in range(i + 1, n):
                Ai, Aj = g[i], g[j]
                Aij = Ai & ~(Aj | (1 << j))
                Aji = Aj & ~(Ai | (1 << i))
                E = bitlist(Aij | Aji)
                s = bin(Aij).count('1')
                subs = list(itertools.combinations(E, s))
                for S in subs:
                    Smask = sum(1 << x for x in S)
                    Emask = Aij | Aji
                    h = list(g)
                    h[i] = (Ai & ~Aij) | Smask
                    h[j] = (Aj & ~Aji) | (Emask & ~Smask)
                    P[a][idx[tuple(h)]] += Fraction(1, npairs * len(subs))
    return P, idx

def delete_vertex(g, v, n):
    keep = [x for x in range(n) if x != v]
    new = []
    for i in keep:
        m = 0
        for k, j in enumerate(keep):
            if (g[i] >> j) & 1:
                m |= 1 << k
        new.append(m)
    return tuple(new)

def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    fails = []
    checked = 0; neg_fail = 0; neg_checked = 0
    allgroups = {}
    for n in range(3, nmax + 1):
        groups = {}
        for g in digraphs(n):
            groups.setdefault(degs(g, n), []).append(g)
        allgroups[n] = groups
        print(f"n={n}: {len(groups)} degree vectors")
        for d, states in groups.items():
            if len(states) > 120 or len(states) < 2:
                continue
            for v in range(n):
                o, i_ = d[v]
                out_ext = o in (0, n - 1)
                in_ext = i_ in (0, n - 1)
                if out_ext and in_ext:
                    # core
                    reps = {}
                    for g in states:
                        reps.setdefault(delete_vertex(g, v, n), []).append(g)
                    core_states = sorted(set(reps))
                    ok = all(len(x) == 1 for x in reps.values())
                    dprime = degs(core_states[0], n - 1)
                    groups_core = set(h for h in core_states)
                    # onto Omega_d': count of digraphs on n-1 with degree vector dprime
                    full = allgroups[n - 1].get(dprime, [])
                    ok = ok and (set(full) == set(core_states))
                    P, idx = kernel(states, n)
                    Pc, idxc = kernel(core_states, n - 1)
                    alpha = Fraction(comb(n - 1, 2), comb(n, 2))
                    good = ok
                    if good:
                        for g in states:
                            for h in states:
                                lhs = P[idx[g]][idx[h]]
                                gc, hc = delete_vertex(g, v, n), delete_vertex(h, v, n)
                                rhs = (1 - alpha) * (1 if g == h else 0) + alpha * Pc[idxc[gc]][idxc[hc]]
                                if lhs != rhs:
                                    good = False; break
                            if not good: break
                    checked += 1
                    if not good:
                        fails.append((n, d, v))
                elif out_ext != in_ext:
                    # negative control: only one of out-/in-degree extreme: some pair {i,j} not containing v
                    # exchanges arcs involving v (v in E = A_{i-j} u A_{j-i} or v's out-arcs move), so v is not forced
                    neg_checked += 1
                    moved = False
                    for g in states:
                        for i in range(n):
                            for j in range(i + 1, n):
                                if v in (i, j):
                                    continue
                                Ai, Aj = g[i], g[j]
                                E = (Ai & ~(Aj | (1 << j))) | (Aj & ~(Ai | (1 << i)))
                                if (E >> v) & 1:
                                    moved = True
                    if moved:
                        neg_fail += 1
    print(f"forced (out and in extreme) cases checked: {checked}; failures: {len(fails)}")
    print(f"control (exactly one of out-/in-degree extreme; the identity need not hold): {neg_checked} (d,v) cases, v is exchanged in some pair update in {neg_fail}")
    if checked == 0 or fails:
        print("FAIL", fails[:5]); sys.exit(1)
    print("RESULT: directed forced-vertex time change alpha=(n-2)/n verified on", checked, "cases, n<=", nmax)
    print("PASS")

if __name__ == '__main__':
    main()
