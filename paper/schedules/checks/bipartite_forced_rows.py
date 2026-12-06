"""Item 14: forced rows/columns in the row-pair Curveball chain on binary matrices with fixed margins (r, c).
Chain: uniform pair of the m rows, redistribute the exclusive ones of the pair uniformly (kernel = fibre average).
Claims checked exactly (python-flint, Fractions), all margins with m<=5 rows, n<=4 columns, <=200 states:
 (R) if row v is all-zero or all-one, then P_(r,c) = (1-a) Id + a P_core with a = C(m-1,2)/C(m,2) = (m-2)/m, where the core
     deletes row v (and subtracts 1 from every column sum if v is all-one); spectrum map and gap = a * core gap.
 (C) if column w is all-zero or all-one (forced column), deleting it gives the SAME kernel (no time change).
Prints PASS/FAIL."""
import itertools, sys
from fractions import Fraction
from math import comb
from flint import fmpq, fmpq_mat, fmpq_poly

def matrices(r, c):
    m, n = len(r), len(c)
    rows = [[x for x in range(1 << n) if bin(x).count('1') == ri] for ri in r]
    out = []
    for combo in itertools.product(*rows):
        colsum = [sum((x >> j) & 1 for x in combo) for j in range(n)]
        if colsum == list(c): out.append(combo)
    return out

def kernel(states, m):
    idx = {s: k for k, s in enumerate(states)}
    N = len(states)
    M = fmpq_mat(N, N)
    pairs = list(itertools.combinations(range(m), 2))
    for s in states:
        for (i, j) in pairs:
            ri, rj = s[i], s[j]
            E = ri ^ rj; com = ri & rj
            k = bin(ri & ~rj).count('1')
            bitsE = [b for b in range(E.bit_length()) if (E >> b) & 1]
            subs = [sum(1 << b for b in cmb) for cmb in itertools.combinations(bitsE, k)]
            for A in subs:
                t = list(s); t[i] = com | A; t[j] = com | (E ^ A)
                M[idx[s], idx[tuple(t)]] += fmpq(1, len(subs) * len(pairs))
    return M

def spec(M):
    cp = fmpq_poly(M.charpoly()); c, f = cp.factor()
    ev = {}
    for p, mu in f:
        if p.degree() != 1: return None
        ev[-p[0] / p[1]] = ev.get(-p[0] / p[1], 0) + mu
    return ev

fails = 0; nR = 0; nC = 0
def chk(c, msg):
    global fails
    if not c: fails += 1; print("FAIL", msg)

for m in range(3, 6):
    for n in range(2, 5):
        for r in itertools.product(range(n + 1), repeat=m):
            if list(r) != sorted(r): continue
            for c in itertools.product(range(m + 1), repeat=n):
                if list(c) != sorted(c) or sum(c) != sum(r): continue
                S = matrices(r, c)
                if not (2 <= len(S) <= 200): continue
                # (R): forced row
                for v in range(m):
                    if r[v] in (0, n):
                        r2 = tuple(r[:v] + r[v + 1:]); c2 = tuple(x - (1 if r[v] == n else 0) for x in c)
                        S2 = matrices(r2, c2)
                        if len(S2) != len(S): chk(False, f"bijection {r} {c}"); continue
                        P = kernel(S, m)
                        Pc = kernel(S2, m - 1)
                        # states correspond by deleting row v
                        idx2 = {s: k for k, s in enumerate(S2)}
                        perm = [idx2[tuple(s[:v] + s[v + 1:])] for s in S]
                        N = len(S)
                        a = fmpq(comb(m - 1, 2), comb(m, 2))
                        I = fmpq_mat(N, N)
                        for k in range(N): I[k, k] = 1
                        Pcp = fmpq_mat(N, N)
                        for x in range(N):
                            for y in range(N): Pcp[x, y] = Pc[perm[x], perm[y]]
                        chk(P == I * (1 - a) + Pcp * a, f"time change {r} {c} v={v}")
                        nR += 1
                        break
                # (C): forced column
                for w in range(n):
                    if c[w] in (0, m):
                        c2 = tuple(c[:w] + c[w + 1:])
                        r2 = tuple(x - (1 if c[w] == m else 0) for x in r)
                        if any(x < 0 for x in r2): continue
                        S2 = matrices(r2, c2)
                        if len(S2) != len(S): chk(False, f"col bijection {r} {c}"); continue
                        idx2 = {s: k for k, s in enumerate(S2)}
                        def dele(s):
                            out = []
                            for x in s:
                                lo = x & ((1 << w) - 1); hi = x >> (w + 1)
                                out.append(lo | (hi << w))
                            return tuple(out)
                        P = kernel(S, m); P2 = kernel(S2, m)
                        perm = [idx2[dele(s)] for s in S]
                        N = len(S)
                        chk(all(P[x, y] == P2[perm[x], perm[y]] for x in range(N) for y in range(N)), f"forced column {r} {c} w={w}")
                        nC += 1
                        break
print(f"forced-row identity verified on {nR} margins, forced-column invariance on {nC} margins, failures {fails}")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
