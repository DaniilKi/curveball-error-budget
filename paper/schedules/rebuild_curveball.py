"""Independent exact rebuild of the Curveball time-change, two-hub split gap and schedule results.

Own enumerator (backtracking on adjacency rows) and own kernel (the fibre of a pair is the set of
states with the same signature: edges away from the pair, the mutual edge, and the union and
intersection of the outside neighbourhoods; all states share the degree sequence). Exact
rationals (sympy). Prints PASS or FAIL and exits non-zero on failure.
"""
import sys
import itertools
from math import comb
import sympy as sp

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


def graphs(deg):
    """All labelled simple graphs with degree sequence deg (frozensets of (i,j), i<j)."""
    n = len(deg)
    out = []

    def rec(v, resid, edges):
        if v == n:
            out.append(frozenset(edges))
            return
        cand = [w for w in range(v + 1, n) if resid[w] > 0]
        for S in itertools.combinations(cand, resid[v]):
            r = list(resid)
            for w in S:
                r[w] -= 1
            rec(v + 1, r, edges + [(v, w) for w in S])
    rec(0, list(deg), [])
    return out


def outside_nbrs(g, u, pair):
    return frozenset(w for e in g if u in e for w in e if w != u and w not in pair)


def signature(g, i, j):
    away = frozenset(e for e in g if i not in e and j not in e)
    ni, nj = outside_nbrs(g, i, (i, j)), outside_nbrs(g, j, (i, j))
    return (away, (min(i, j), max(i, j)) in g, ni | nj, ni & nj)


def kernel(states, n, pairs=None):
    pairs = list(itertools.combinations(range(n), 2)) if pairs is None else pairs
    N = len(states)
    P = sp.zeros(N, N)
    for (i, j) in pairs:
        groups = {}
        for k, g in enumerate(states):
            groups.setdefault(signature(g, i, j), []).append(k)
        for grp in groups.values():
            w = sp.Rational(1, len(pairs) * len(grp))
            for a in grp:
                for b in grp:
                    P[a, b] += w
    return P


def tvs(M):
    N = M.shape[0]
    u = sp.Rational(1, N)
    return [sum(abs(M[s, k] - u) for k in range(N)) / 2 for s in range(N)]


def tv_max(P, t):
    return max(tvs(P**t))


def first_time(P, tol):
    M = sp.eye(P.shape[0])
    t = 0
    while True:
        if max(tvs(M)) <= tol:
            return t
        M = M * P
        t += 1
        if t > 5000:
            raise RuntimeError("no mixing found")


def nz(d):
    return {sp.nsimplify(k): v for k, v in d.items()}


# ------------------------------------------------------------------ 1. time change
def peel(deg):
    """Remove degree-0 or full-degree vertices repeatedly. Returns (kept labels, core degrees, deleted)."""
    labels = list(range(len(deg)))
    d = list(deg)
    deleted = []
    changed = True
    while changed and d:
        changed = False
        for pos, x in enumerate(d):
            if x == 0 or x == len(d) - 1:
                deleted.append((labels[pos], "isolate" if x == 0 else "universal"))
                if x != 0:
                    d = [y - 1 for y in d]
                del d[pos]
                del labels[pos]
                changed = True
                break
    return labels, d, deleted


def restrict(g, labels):
    idx = {l: k for k, l in enumerate(labels)}
    return frozenset((idx[a], idx[b]) for (a, b) in g if a in idx and b in idx)


def graphical_sequences(n):
    seen = []
    for deg in itertools.product(range(n), repeat=n):
        if sum(deg) % 2 or list(deg) != sorted(deg, reverse=True):
            continue
        if graphs(list(deg)):
            seen.append(deg)
    return seen


def test_time_change(maxn):
    count = multi = 0
    for n in range(3, maxn + 1):
        for deg in graphical_sequences(n):
            labels, dcore, deleted = peel(deg)
            if not deleted:
                continue
            m = len(labels)
            S = graphs(list(deg))
            Pn = kernel(S, n)
            count += 1
            if m < 2:
                check(len(S) == 1, f"{deg}: m<2 but several states")
                continue
            core = graphs(dcore)
            pos = {g: k for k, g in enumerate(core)}
            imgs = [restrict(g, labels) for g in S]
            check(len(set(imgs)) == len(S) == len(core) and set(imgs) == set(core), f"{deg}: restriction not a bijection")
            order = [pos[im] for im in imgs]
            Pm = kernel(core, m)
            Pm_re = sp.Matrix(len(S), len(S), lambda a, b: Pm[order[a], order[b]])
            alpha = sp.Rational(comb(m, 2), comb(n, 2))
            check(Pn == (1 - alpha) * sp.eye(len(S)) + alpha * Pm_re, f"{deg}: P_n != (1-a)I + a P_m")
            if len(S) > 1:
                multi += 1
                en, em = nz(Pn.eigenvals()), nz(Pm_re.eigenvals())
                mapped = {}
                for ev, mu in em.items():
                    k = sp.nsimplify(1 - alpha + alpha * ev)
                    mapped[k] = mapped.get(k, 0) + mu
                check(en == mapped, f"{deg}: spectrum map")
                gn = 1 - max(e for e in en if e != 1)
                gm = 1 - max(e for e in em if e != 1)
                check(gn == alpha * gm, f"{deg}: gap {gn} != {alpha}*{gm}")
                if n >= 4:
                    check(gn >= sp.Rational(2, comb(n, 2)), f"{deg}: gap below 2/C(n,2)")
                for t in (1, 2, 3, 5):
                    mix = sp.zeros(len(S), len(S))
                    for j in range(t + 1):
                        mix += sp.binomial(t, j) * alpha**j * (1 - alpha)**(t - j) * Pm_re**j
                    check(Pn**t == mix, f"{deg}: binomial mixture t={t}")
    print(f"time change: {count} degree sequences with a forced vertex, n<={maxn}; {multi} with more than one state: "
          "P_n=(1-a)I+aP_m, spectrum map, gap scaling, binomial mixture verified")


def test_example_150():
    deg = [1, 1, 1, 1, 0, 0]
    S = graphs(deg)
    P = kernel(S, 6)
    check(len(S) == 3, "three matchings")
    check(nz(P.eigenvals()) == {1: 1, sp.Rational(4, 5): 2}, "six-label eigenvalues")
    for t in (1, 3, 10):
        check(tv_max(P, t) == sp.Rational(2, 3) * sp.Rational(4, 5)**t, "six-label TV law")
    check(first_time(P, sp.Rational(1, 100)) == 19, "19 original attempts")
    labels, dc, _ = peel(deg)
    Pc = kernel(graphs(dc), 4)
    check(nz(Pc.eigenvals()) == {1: 1, sp.Rational(1, 2): 2}, "core eigenvalues")
    check(all(Pc[a, b] == sp.Rational(1, 6) for a in range(3) for b in range(3) if a != b), "core off-diagonal 1/6")
    for t in (1, 3, 10):
        check(tv_max(Pc, t) == sp.Rational(2, 3) * sp.Rational(1, 2)**t, "core TV law")
    check(first_time(Pc, sp.Rational(1, 100)) == 7, "7 core attempts")
    print("(1,1,1,1,0,0): core gap 1/2, six-label gap 1/5, TV (2/3)(4/5)^t; 7 core and 19 original attempts at 1/100")


# ------------------------------------------------------------------ 2. two-hub blocks
def block_degrees(blocks):
    """Ordered two-hub blocks (t,p): hubs degrees p+1, t-p+1, t leaves of degree 1; every hub
    of a block is adjacent to all vertices of later blocks (each vertex gains 2 per earlier block)."""
    sizes = [t + 2 for t, p in blocks]
    deg = []
    for b, (t, p) in enumerate(blocks):
        later = sum(sizes[b + 1:])
        deg += [p + 1 + later + 2 * b, t - p + 1 + later + 2 * b] + [1 + 2 * b] * t
    return deg


def theory_spectrum(blocks):
    n = sum(t + 2 for t, p in blocks)
    C = comb(n, 2)
    per = []
    for t, p in blocks:
        lst = [(sp.Integer(0), 1)]
        for j in range(1, min(p, t - p) + 1):
            lst.append((1 + sp.Rational(j * (t + 1 - j), 2), comb(t, j) - comb(t, j - 1)))
        per.append(lst)
    spec = {}
    for combo in itertools.product(*per):
        a = sum(x for x, _ in combo)
        m = 1
        for _, mm in combo:
            m *= mm
        ev = 1 - a / C
        spec[ev] = spec.get(ev, 0) + m
    return spec


def test_split_gap(cases):
    for blocks in cases:
        deg = block_degrees(blocks)
        n = len(deg)
        S = graphs(deg)
        expect = 1
        for t, p in blocks:
            expect *= comb(t, p)
        check(len(S) == expect, f"{blocks}: state count {len(S)} vs {expect}")
        P = kernel(S, n)
        ev = nz(P.eigenvals())
        check(ev == nz(theory_spectrum(blocks)), f"{blocks}: spectrum differs from formula")
        gap = 1 - max(e for e in ev if e != 1)
        formula = sp.Rational(min(t + 2 for t, p in blocks), n * (n - 1))
        check(gap == formula, f"{blocks}: gap {gap} vs {formula}")
        check(gap >= sp.Rational(2, comb(n, 2)), f"{blocks}: gap below 2/C(n,2)")
        print(f"two-hub {blocks}: degrees {sorted(deg, reverse=True)}, {len(S)} states, gap {gap} = {formula}")
        if len(blocks) == 1:
            t, p = blocks[0]
            check(gap == sp.Rational(1, t + 1), f"single block gap 1/(t+1) fails {blocks}")


def test_eleven():
    blocks = [(4, 2), (3, 1)]
    deg = block_degrees(blocks)
    check(sorted(deg, reverse=True) == [8, 8, 5, 4, 3, 3, 3, 1, 1, 1, 1], f"degrees {deg}")
    S = graphs(deg)
    check(len(S) == 18, "18 states")
    P = kernel(S, 11)
    exp = {1: 1, sp.Rational(21, 22): 2, sp.Rational(52, 55): 3, sp.Rational(51, 55): 2,
           sp.Rational(9, 10): 6, sp.Rational(97, 110): 4}
    check(nz(P.eigenvals()) == exp, "eleven-label spectrum")
    tol = sp.Rational(1, 100)
    M = sp.eye(18)
    first = None
    prev = None
    for t in range(1, 200):
        M = M * P
        ds = tvs(M)
        check(len(set(ds)) == 1, "starts not equivalent")
        if max(ds) <= tol:
            first = t
            break
        prev = max(ds)
    check(first == 92, f"first time {first}")
    print(f"eleven labels: 18 states, exact spectrum, gap 1/22; first time {first}; TV(91)={float(prev):.12f}, TV(92)={float(max(ds)):.12f}")



# ------------------------------------------------------------------ 2b. split identity (Lemma 2)
def check_split_identity(deg, U, B, label):
    """U, B partition range(n) (K first, then I inside U). Verify the hypothesis, the product bijection and
    P = (1-a-b) Id + a (P_U (x) Id) + b (Id (x) P_B) entrywise."""
    n = len(deg)
    S = graphs(deg)
    # K = vertices of U adjacent to all of B in the first state, I = the rest of U
    g0 = S[0]
    K = [v for v in U if all(((min(v, w), max(v, w)) in g0) for w in B)] if B else []
    I = [v for v in U if v not in K]
    kk = len(K)
    check(sum(deg[v] for v in K) - sum(deg[v] for v in I) == kk * (kk - 1) + kk * len(B), f"{label}: degree equality")
    dU = [deg[v] - len(B) if v in K else deg[v] for v in U]
    dB = [deg[v] - kk for v in B]
    SU, SB = graphs(dU), graphs(dB)
    ui = {g: a for a, g in enumerate(SU)}
    bi = {g: a for a, g in enumerate(SB)}
    coords = [(ui[restrict(g, U)], bi[restrict(g, B)]) for g in S]
    check(len(set(coords)) == len(S) == len(SU) * len(SB), f"{label}: product bijection")
    P = kernel(S, n)
    PU, PB = kernel(SU, len(U)), kernel(SB, len(B))
    al = sp.Rational(comb(len(U), 2), comb(n, 2))
    be = sp.Rational(comb(len(B), 2), comb(n, 2))
    ok = True
    for a, (u1, b1) in enumerate(coords):
        for c, (u2, b2) in enumerate(coords):
            val = (1 - al - be) * int(a == c) + al * PU[u1, u2] * int(b1 == b2) + be * int(u1 == u2) * PB[b1, b2]
            if P[a, c] != val:
                ok = False
    check(ok, f"{label}: P != (1-a-b)Id + a PU(x)Id + b Id(x)PB")
    print(f"split identity {label}: K={K}, I={I}, |U|={len(U)}, |B|={len(B)}, {len(S)} = {len(SU)}x{len(SB)} states, kernel factorization exact")

# ------------------------------------------------------------------ 3. 53 / 19 / 17
def test_schedules():
    deg = [6, 6, 1, 1, 3, 3, 3, 3]
    S = graphs(deg)
    check(len(S) == 6, "six states")
    P = kernel(S, 8)
    check(nz(P.eigenvals()) == {1: 1, sp.Rational(13, 14): 1, sp.Rational(25, 28): 2, sp.Rational(23, 28): 2}, "spectrum")
    tol = sp.Rational(1, 100)
    check(tv_max(P, 52) > tol >= tv_max(P, 53) and first_time(P, tol) == 53, "ordinary 53")
    L = kernel(S, 8, pairs=list(itertools.combinations(range(4), 2)))
    R = kernel(S, 8, pairs=list(itertools.combinations(range(4, 8), 2)))
    check(L * R == R * L, "block kernels commute")

    def Kp(p):
        return p * L + (1 - p) * R
    check(first_time(Kp(sp.Rational(3, 5)), tol) == 19, "p=3/5 first time 19")
    # no p on a 1/200 grid reaches 1% at 18; continuum covered by the marginal argument below
    bad = [sp.Rational(k, 200) for k in range(201) if tv_max(Kp(sp.Rational(k, 200)), 18) <= tol]
    check(not bad, f"p reaching 1% at 18: {bad[:3]}")
    # marginal formulas read off the matrices
    c1 = [frozenset(e for e in g if e[0] < 2 and 2 <= e[1] < 4) for g in S]
    c2 = [frozenset(e for e in g if e[0] >= 4) for g in S]
    check(len(set(c1)) == 2 and len(set(c2)) == 3, "coordinate counts")

    def marg(K, c, t):
        row = (K**t).row(0)
        acc = {}
        for k, v in enumerate(row):
            acc[c[k]] = acc.get(c[k], 0) + v
        vals = set(c)
        return sum(abs(acc[x] - sp.Rational(1, len(vals))) for x in vals) / 2
    for pv in (sp.Rational(1, 5), sp.Rational(117, 200), sp.Rational(9, 10)):
        for t in (3, 7, 18):
            check(marg(Kp(pv), c1, t) == (1 - pv / 3)**t / 2, "two-state marginal")
            check(marg(Kp(pv), c2, t) == sp.Rational(2, 3) * ((1 + pv) / 2)**t, "three-state marginal")
    pst = sp.Rational(117, 200)
    check(1 - pst / 3 == sp.Rational(161, 200) and (1 + pst) / 2 == sp.Rational(317, 400), "threshold arithmetic")
    check(sp.Rational(161, 200)**18 / 2 > tol and sp.Rational(2, 3) * sp.Rational(317, 400)**18 > tol, "continuum bound")
    # lower bound for every p: p<=117/200 -> first marginal >= (161/200)^18/2 ; p>=117/200 -> second marginal >= (2/3)(317/400)^18
    # predetermined schedules at 16 and 17
    for T in (16, 17):
        passing = []
        for a in range(T + 1):
            ds = tvs(L**a * R**(T - a))
            check(len(set(ds)) == 1, "starts equal")
            if ds[0] <= tol:
                passing.append(a)
            if (a, T - a) == (10, 7):
                check(ds[0] == sp.Rational(512, 59049), "512/59049")
        check(passing == ([] if T == 16 else [10]), f"T={T}: passing {passing}")
    # every order of a (10,7) schedule is the same operator because L,R commute (checked above)
    print("schedules (6,6,1,1,3,3,3,3): ordinary 53; fixed block probability 19 at p=3/5, none at 18; predetermined 17 = (10,7), 16 impossible")


if __name__ == "__main__":
    print("Exact rebuild of Curveball time change, two-hub split gap and schedules")
    test_time_change(6)
    test_example_150()
    test_split_gap([[(2, 1)], [(3, 1)], [(4, 2)], [(4, 1)], [(5, 2)], [(2, 1), (2, 1)],
                    [(2, 1), (3, 1)], [(3, 1), (2, 1)], [(4, 2), (2, 1)], [(3, 1), (3, 1)]])
    test_eleven()
    check_split_identity([6, 6, 1, 1, 3, 3, 3, 3], [0, 1, 2, 3], [4, 5, 6, 7], "(6,6,1,1,3,3,3,3)")
    for blocks in ([(2, 1), (2, 1)], [(2, 1), (3, 1)], [(3, 1), (2, 1)], [(4, 2), (2, 1)], [(3, 1), (3, 1)]):
        dg = block_degrees(blocks)
        nb = blocks[0][0] + 2
        check_split_identity(dg, list(range(nb)), list(range(nb, len(dg))), f"blocks {blocks}")
    test_schedules()
    if FAILS:
        print("FAIL", len(FAILS))
        sys.exit(1)
    print("PASS")
