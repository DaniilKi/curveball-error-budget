"""Second, independent exact rebuild of the Curveball time-change / split results (hardening pass).

Differences from claude/papers/curveball/checks/rebuild_curveball.py:
  * graphs are tuples of adjacency bitmasks, enumerated by a different backtracking;
  * the kernel is built from the REDISTRIBUTION RULE of the paper's Section 1 (draw a uniform s-subset of E,
    give it to i, the rest to j), not from fibre signatures; a separate fibre-signature kernel is built
    only to test the paper's "equivalently" sentence;
  * exact linear algebra with python-flint (fmpq_mat, charpoly factorisation), not sympy;
  * ranges are larger (n <= 7 for the time change, all graphical sequences n <= 7 for the gap >= 2/C(n,2) scan,
    exhaustive search over all (K, I, B) splits for the kernel factorisation).
Prints parameters and PASS or FAIL; exits non-zero on failure.
"""
import sys
import itertools
from fractions import Fraction
from math import comb
import numpy as np
from flint import fmpq, fmpq_mat, fmpq_poly

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)
        return False
    return True


# ----------------------------------------------------------------------------- graphs as bitmask tuples
def realizations(deg):
    n = len(deg)
    out = []

    def rec(v, resid, adj):
        if v == n:
            if all(r == 0 for r in resid):
                out.append(tuple(adj))
            return
        need = resid[v]
        later = [w for w in range(v + 1, n) if resid[w] > 0]
        if need > len(later):
            return
        for S in itertools.combinations(later, need):
            r = list(resid)
            a = list(adj)
            r[v] = 0
            for w in S:
                r[w] -= 1
                a[v] |= 1 << w
                a[w] |= 1 << v
            # prune: every later vertex must still be able to reach its residual degree
            if any(r[w] > n - v - 2 for w in range(v + 1, n)):
                continue
            rec(v + 1, r, a)
    rec(0, list(deg), [0] * n)
    return out


def popcount(x):
    return bin(x).count("1")


def bits(x):
    out = []
    i = 0
    while x:
        if x & 1:
            out.append(i)
        x >>= 1
        i += 1
    return out


def redistribute(g, i, j, n):
    """All graphs reachable by the pair update at {i,j}, each with its probability (rule of Section 1)."""
    outside = ((1 << n) - 1) & ~((1 << i) | (1 << j))
    Ni, Nj = g[i] & outside, g[j] & outside
    C, E = Ni & Nj, Ni ^ Nj
    s = popcount(Ni & ~Nj)
    Eb = bits(E)
    cnt = comb(len(Eb), s)
    res = []
    for A in itertools.combinations(Eb, s):
        Am = 0
        for x in A:
            Am |= 1 << x
        Ni2, Nj2 = C | Am, C | (E ^ Am)
        a = list(g)
        keep = ~((1 << i) | (1 << j))
        for x in Eb:
            a[x] = g[x] & keep
        a[i] = (g[i] & (1 << j)) | Ni2
        a[j] = (g[j] & (1 << i)) | Nj2
        for x in bits(Ni2):
            a[x] |= 1 << i
        for x in bits(Nj2):
            a[x] |= 1 << j
        res.append(tuple(a))
    return res, cnt


def kernel_redistribution(states, n):
    """Exact kernel as dict-of-rows with Fractions (rule of Section 1); asserts closure on the state set."""
    idx = {g: k for k, g in enumerate(states)}
    pairs = list(itertools.combinations(range(n), 2))
    rows = []
    for g in states:
        row = {}
        for (i, j) in pairs:
            res, cnt = redistribute(g, i, j, n)
            for h in res:
                row[idx[h]] = row.get(idx[h], Fraction(0)) + Fraction(1, len(pairs) * cnt)
        rows.append(row)
    return rows


def kernel_fibre(states, n):
    """Kernel from fibre signatures (away edges, mutual edge, union, intersection): the paper's 'equivalently'."""
    pairs = list(itertools.combinations(range(n), 2))
    rows = [dict() for _ in states]
    for (i, j) in pairs:
        keep = ~((1 << i) | (1 << j))
        groups = {}
        for k, g in enumerate(states):
            outside = ((1 << n) - 1) & keep
            Ni, Nj = g[i] & outside, g[j] & outside
            away = tuple(g[x] & keep if x not in (i, j) else 0 for x in range(n))
            sig = (away, bool(g[i] >> j & 1), Ni | Nj, Ni & Nj)
            groups.setdefault(sig, []).append(k)
        for grp in groups.values():
            w = Fraction(1, len(pairs) * len(grp))
            for a in grp:
                for b in grp:
                    rows[a][b] = rows[a].get(b, Fraction(0)) + w
    return rows


def to_mat(rows):
    N = len(rows)
    M = fmpq_mat(N, N)
    for a, r in enumerate(rows):
        for b, v in r.items():
            M[a, b] = fmpq(v.numerator, v.denominator)
    return M


def eig_rational(M):
    """Eigenvalues with multiplicity from the factorised characteristic polynomial; None if a factor is non-linear."""
    cp = M.charpoly()
    _, facs = fmpq_poly(cp).factor()
    ev = {}
    for f, m in facs:
        if f.degree() != 1:
            return None
        root = -f[0] / f[1]
        ev[Fraction(int(root.p), int(root.q))] = ev.get(Fraction(int(root.p), int(root.q)), 0) + m
    return ev


def second(ev):
    """Return (lambda_2, multiplicity of 1)."""
    m1 = ev.get(Fraction(1), 0)
    rest = [e for e in ev if e != 1]
    return (max(rest) if rest else None), m1


def graphical_sequences(n):
    seen = []
    for deg in itertools.product(range(n), repeat=n):
        if sum(deg) % 2 or list(deg) != sorted(deg, reverse=True):
            continue
        # Erdos-Gallai
        ok = True
        for k in range(1, n + 1):
            if sum(deg[:k]) > k * (k - 1) + sum(min(x, k) for x in deg[k:]):
                ok = False
                break
        if ok:
            seen.append(deg)
    return seen


# ----------------------------------------------------------------------------- tests
def test_equivalence_and_lemma0(maxn=6):
    seqs = states_total = 0
    for n in range(3, maxn + 1):
        for deg in graphical_sequences(n):
            S = realizations(deg)
            if not S:
                check(False, f"{deg}: graphical but no realization")
                continue
            kr, kf = kernel_redistribution(S, n), kernel_fibre(S, n)
            check(kr == kf, f"{deg}: redistribution kernel != fibre kernel")
            # Lemma 0 : nested -> fibre singleton
            for g in S:
                for (i, j) in itertools.combinations(range(n), 2):
                    outside = ((1 << n) - 1) & ~((1 << i) | (1 << j))
                    Ni, Nj = g[i] & outside, g[j] & outside
                    if (Ni & ~Nj) == 0 or (Nj & ~Ni) == 0:
                        res, cnt = redistribute(g, i, j, n)
                        check(cnt == 1 and res == [g], f"{deg}: Lemma 0 fails")
            seqs += 1
            states_total += len(S)
    print(f"redistribution kernel == fibre kernel and Lemma 0, all graphical sequences n<=%d: {seqs} sequences, {states_total} states" % maxn)


def peel_once(deg):
    n = len(deg)
    for v, x in enumerate(deg):
        if x == 0 or x == n - 1:
            rest = [y - (1 if x == n - 1 else 0) for u, y in enumerate(deg) if u != v]
            return v, rest
    return None


def delete_vertex(g, v, n):
    out = []
    for u in range(n):
        if u == v:
            continue
        a = g[u]
        low = a & ((1 << v) - 1)
        high = a >> (v + 1)
        out.append(low | (high << v))
    return tuple(out)


def mat_pow(M, t):
    R = fmpq_mat(M.nrows(), M.nrows())
    for k in range(M.nrows()):
        R[k, k] = 1
    for _ in range(t):
        R = R * M
    return R


def test_time_change(maxn=7, max_states=120):
    count = multi = skipped = 0
    for n in range(3, maxn + 1):
        for deg in graphical_sequences(n):
            pv = peel_once(deg)
            if pv is None:
                continue
            v, drest = pv
            S = realizations(deg)
            m = n - 1
            if m < 2:
                check(len(S) == 1, f"{deg}: one core vertex but several states")
                continue
            core = realizations(drest)
            img = [delete_vertex(g, v, n) for g in S]
            check(len(set(img)) == len(S) == len(core) and set(img) == set(core), f"{deg}: restriction not a bijection")
            alpha = Fraction(comb(m, 2), comb(n, 2))
            check(alpha == Fraction(n - 2, n), f"{deg}: alpha != (n-2)/n")
            if len(S) > max_states:
                skipped += 1
                continue
            cpos = {g: k for k, g in enumerate(core)}
            order = [cpos[x] for x in img]
            Pn = kernel_redistribution(S, n)
            Pc = kernel_redistribution(core, m)
            ok = True
            for a in range(len(S)):
                for b in range(len(S)):
                    lhs = Pn[a].get(b, Fraction(0))
                    rhs = (1 - alpha) * (a == b) + alpha * Pc[order[a]].get(order[b], Fraction(0))
                    if lhs != rhs:
                        ok = False
            check(ok, f"{deg}: P_n != (1-a)I + a P_core")
            count += 1
            if len(S) > 1:
                multi += 1
                Mn = to_mat(Pn)
                Mc = fmpq_mat(len(S), len(S))
                for a in range(len(S)):
                    for b in range(len(S)):
                        val = Pc[order[a]].get(order[b], Fraction(0))
                        Mc[a, b] = fmpq(val.numerator, val.denominator)
                en, ec = eig_rational(Mn), eig_rational(Mc)
                if en is None or ec is None:
                    skipped += 1
                    continue
                mapped = {}
                for e, mu in ec.items():
                    k = 1 - alpha + alpha * e
                    mapped[k] = mapped.get(k, 0) + mu
                check(en == mapped, f"{deg}: eigenvalue map")
                l2n, m1 = second(en)
                l2c, m1c = second(ec)
                check(m1 == 1 and m1c == 1, f"{deg}: eigenvalue 1 not simple")
                check(1 - l2n == alpha * (1 - l2c), f"{deg}: gap scaling")
                if n >= 4:
                    check(1 - l2n >= Fraction(2, comb(n, 2)), f"{deg}: gap below 2/C(n,2)")
                a_ = fmpq(alpha.numerator, alpha.denominator)
                for t in (1, 2, 3, 4):
                    mix = fmpq_mat(len(S), len(S))
                    for jj in range(t + 1):
                        coef = fmpq(comb(t, jj)) * a_ ** jj * (1 - a_) ** (t - jj)
                        mix += mat_pow(Mc, jj) * coef
                    check(mat_pow(Mn, t) == mix, f"{deg}: binomial mixture t={t}")
    print(f"time change on all graphical sequences with a forced vertex, 3<=n<={maxn} (states<={max_states} for matrices): "
          f"{count} sequences verified for P=(1-a)I+aP_core, {multi} with >1 state (spectrum map, gap scaling, binomial mixture t=1..4); {skipped} too large/unfactored")


def classify_splits(deg):
    """All assignments label -> K/I/B (B possibly empty? we require |B|>=1 and |U|>=1) satisfying the Lemma 3 degree identity."""
    n = len(deg)
    out = []
    for assign in itertools.product("KIB", repeat=n):
        K = [v for v in range(n) if assign[v] == "K"]
        I = [v for v in range(n) if assign[v] == "I"]
        B = [v for v in range(n) if assign[v] == "B"]
        if not (K or I) or not B:
            continue
        k = len(K)
        if sum(deg[v] for v in K) - sum(deg[v] for v in I) == k * (k - 1) + k * len(B):
            out.append((K, I, B))
    return out


def sub_graph(g, verts):
    out = []
    pos = {v: p for p, v in enumerate(verts)}
    for v in verts:
        a = 0
        for w in verts:
            if g[v] >> w & 1:
                a |= 1 << pos[w]
        out.append(a)
    return tuple(out)


def test_split(maxn=7, max_states=60):
    nseq = nsplit = nchecked = 0
    for n in range(3, maxn + 1):
        for deg in graphical_sequences(n):
            splits = classify_splits(deg)
            if not splits:
                continue
            nseq += 1
            S = realizations(deg)
            kernel_rows = None
            for (K, I, B) in splits:
                nsplit += 1
                U = K + I
                k = len(K)
                dU = [deg[v] - len(B) for v in K] + [deg[v] for v in I]
                dB = [deg[v] - k for v in B]
                if min(dU + dB + [0]) < 0:
                    check(False, f"{deg}: negative reduced degree {K, I, B}")
                    continue
                SU, SB = realizations(dU), realizations(dB)
                # forced structure (hand proof) and product bijection
                pairs = {}
                for g in S:
                    for a in K:
                        for b in K:
                            if a != b:
                                check(g[a] >> b & 1, f"{deg}: K not clique")
                        for b in B:
                            check(g[a] >> b & 1, f"{deg}: K not joined to B")
                    for a in I:
                        for b in I + B:
                            check(not (g[a] >> b & 1), f"{deg}: I has neighbour in I or B")
                    pairs[g] = (sub_graph(g, U), sub_graph(g, B))
                check(len(set(pairs.values())) == len(S) == len(SU) * len(SB), f"{deg}: product bijection fails for {K, I, B}")
                if len(S) <= max_states and len(U) >= 1:
                    if kernel_rows is None:
                        kernel_rows = kernel_redistribution(S, n)
                    PU = kernel_redistribution(SU, len(U)) if len(U) >= 2 else [{0: Fraction(1)}]
                    PB = kernel_redistribution(SB, len(B)) if len(B) >= 2 else [{0: Fraction(1)}]
                    ui = {g: a for a, g in enumerate(SU)}
                    bi = {g: a for a, g in enumerate(SB)}
                    al = Fraction(comb(len(U), 2), comb(n, 2))
                    be = Fraction(comb(len(B), 2), comb(n, 2))
                    coords = [(ui[pairs[g][0]], bi[pairs[g][1]]) for g in S]
                    ok = True
                    for a, (u1, b1) in enumerate(coords):
                        for c, (u2, b2) in enumerate(coords):
                            val = (1 - al - be) * (a == c)
                            if b1 == b2:
                                val += al * PU[u1].get(u2, Fraction(0))
                            if u1 == u2:
                                val += be * PB[b1].get(b2, Fraction(0))
                            if kernel_rows[a].get(c, Fraction(0)) != val:
                                ok = False
                    check(ok, f"{deg}: kernel factorisation fails for split {K, I, B}")
                    nchecked += 1
    print(f"Lemma 3: {nseq} graphical sequences (n<={maxn}) admit a split; {nsplit} splits (K,I,B), all with forced structure and product bijection; "
          f"kernel factorisation entrywise verified on {nchecked} splits (|Omega|<={max_states}); includes |U|=1 (forced vertex, Theorem 1)")


def block_degrees(blocks):
    sizes = [t + 2 for t, p in blocks]
    deg = []
    for b, (t, p) in enumerate(blocks):
        later = sum(sizes[b + 1:])
        deg += [p + 1 + later + 2 * b, t - p + 1 + later + 2 * b] + [1 + 2 * b] * t
    return deg


def formula_spectrum(blocks):
    n = sum(t + 2 for t, p in blocks)
    C = comb(n, 2)
    per = []
    for t, p in blocks:
        lst = [(Fraction(0), 1)]
        for j in range(1, min(p, t - p) + 1):
            lst.append((1 + Fraction(j * (t + 1 - j), 2), comb(t, j) - comb(t, j - 1)))
        per.append(lst)
    spec = {}
    for combo in itertools.product(*per):
        a = sum(x for x, _ in combo)
        mult = 1
        for _, mm in combo:
            mult *= mm
        ev = 1 - a / C
        spec[ev] = spec.get(ev, 0) + mult
    return spec


def test_blocks():
    cases = []
    for r in (1, 2, 3):
        for combo in itertools.product([(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 2), (5, 1), (6, 3), (2, 1)], repeat=r):
            n = sum(t + 2 for t, p in combo)
            if n <= 12:
                cases.append(list(combo))
    seen = set()
    done = 0
    for blocks in cases:
        key = tuple(blocks)
        if key in seen:
            continue
        seen.add(key)
        deg = block_degrees(blocks)
        n = len(deg)
        expect = 1
        for t, p in blocks:
            expect *= comb(t, p)
        if expect > 140:
            continue
        S = realizations(deg)
        check(len(S) == expect, f"{blocks}: state count {len(S)} != {expect}")
        P = to_mat(kernel_redistribution(S, n))
        ev = eig_rational(P)
        check(ev == formula_spectrum(blocks), f"{blocks}: spectrum differs from Theorem 5")
        l2, m1 = second(ev)
        gap = 1 - l2 if l2 is not None else None
        if gap is not None:
            check(m1 == 1, f"{blocks}: 1 not simple")
            check(gap == Fraction(min(t + 2 for t, p in blocks), n * (n - 1)), f"{blocks}: gap {gap}")
            check(gap >= Fraction(2, comb(n, 2)), f"{blocks}: gap below 2/C(n,2)")
        done += 1
    print(f"Theorem 5: spectrum with multiplicities and gap verified on {done} ordered compositions of up to 3 blocks, n<=12")


def test_eleven():
    blocks = [(4, 2), (3, 1)]
    deg = block_degrees(blocks)
    S = realizations(deg)
    check(sorted(deg, reverse=True) == [8, 8, 5, 4, 3, 3, 3, 1, 1, 1, 1] and len(S) == 18, "eleven-label degrees/states")
    P = to_mat(kernel_redistribution(S, 11))
    exp = {Fraction(1): 1, Fraction(21, 22): 2, Fraction(52, 55): 3, Fraction(51, 55): 2, Fraction(9, 10): 6, Fraction(97, 110): 4}
    check(eig_rational(P) == exp, "eleven-label spectrum")
    # integer arithmetic: M = D P with D a common denominator; TV <= 1/100 iff 100 * sum |18 M^t - D^t| <= 36 * D^t
    from math import lcm
    D = 1
    for a in range(18):
        for b in range(18):
            D = lcm(D, int(P[a, b].q))
    # D*P integer matrix; M^t row sums D^t
    Mi = [[int(P[a, b] * D) for b in range(18)] for a in range(18)]
    check(all(P[a, b] * D == Mi[a][b] for a in range(18) for b in range(18)), "integer scaling")
    cur = [[int(a == b) for b in range(18)] for a in range(18)]
    first = None
    tvs = {}
    for t in range(1, 120):
        cur = [[sum(cur[a][k] * Mi[k][b] for k in range(18)) for b in range(18)] for a in range(18)]
        den = D ** t
        worst = max(sum(abs(18 * cur[a][b] - den) for b in range(18)) for a in range(18))
        tvs[t] = Fraction(worst, 36 * den)
        if first is None and 100 * worst <= 36 * den:
            first = t
            break
    check(first == 92, f"eleven-label first time {first}")
    print(f"eleven labels (independent integer arithmetic): first time within 1/100 = {first}; TV(91)={float(tvs[91]):.12f}, TV(92)={float(tvs[92]):.12f}")


def scan_gap_bound(maxn=7, max_states=2500):
    """Float scan of the gap over all graphical sequences: Short's bound 2/C(n,2); report equality cases and their M."""
    tight = []
    worst = {}
    nseq = 0
    skipped = 0
    for n in range(4, maxn + 1):
        for deg in graphical_sequences(n):
            S = realizations(deg)
            if len(S) < 2:
                continue
            if len(S) > max_states:
                skipped += 1
                continue
            rows = kernel_redistribution(S, n)
            N = len(S)
            M = np.zeros((N, N))
            for a, r in enumerate(rows):
                for b, v in r.items():
                    M[a, b] = float(v)
            check(np.allclose(M, M.T), f"{deg}: kernel not symmetric")
            w = np.linalg.eigvalsh(M)
            gap = 1 - w[-2]
            bound = 2 / comb(n, 2)
            nseq += 1
            if gap < bound - 1e-9:
                check(False, f"{deg}: gap {gap} < 2/C(n,2) = {bound}")
            if abs(gap - bound) < 1e-9:
                tight.append((n, deg, N))
            worst[n] = min(worst.get(n, 9), gap / bound)
    print(f"Short's bound gap >= 2/C(n,2): scanned {nseq} graphical sequences with >1 state, 4<=n<={maxn} (skipped {skipped} with >{max_states} states): no violation")
    print("  min gap/(2/C(n,2)) per n:", {k: round(v, 6) for k, v in worst.items()})
    print(f"  equality (gap = 2/C(n,2)) for {len(tight)} sequences; with M>2 realizations:")
    for n, deg, N in tight:
        if N > 2:
            print(f"    n={n} d={deg} M={N}")
    return tight


if __name__ == "__main__":
    print("Independent exact rebuild (hardening pass): bitmask graphs, redistribution kernel, python-flint")
    test_equivalence_and_lemma0(6)
    test_time_change(7)
    test_split(7)
    test_blocks()
    test_eleven()
    scan_gap_bound(8, 1200)
    if FAILS:
        print("FAIL", len(FAILS))
        sys.exit(1)
    print("PASS")
