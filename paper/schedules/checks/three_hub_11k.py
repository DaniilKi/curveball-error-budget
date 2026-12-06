"""Round 2: three-hub blocks with hub leaf counts (1,1,k): exact spectrum (python-flint, exact charpoly of
C(n,2)(I-P) over Q, factorised).  Parameters: k = 1..K, t = k+2 leaves, n = k+5 vertices, N = t(t-1) states
(hubs form a triangle; hub degrees 3,3,k+2; leaves degree 1).  Kernel: redistribution rule of independent_rebuild.py.
Reports every distinct eigenvalue of C(n,2)(I-P) (all rational here) with multiplicity, and tests the conjecture
a_min = C(t+1,2)/(t-1).  Prints PASS/FAIL."""
import sys, time
sys.path.insert(0, '.')
import independent_rebuild as ir
from math import comb
from flint import fmpq_mat, fmpq_poly, fmpq
K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
ok = True
for k in range(1, K + 1):
    t0 = time.time()
    ps = (1, 1, k); t = k + 2; deg = [p + 2 for p in ps] + [1] * t; n = len(deg)
    S = ir.realizations(deg); N = len(S)
    assert N == t * (t - 1), (N, t)
    P = ir.to_mat(ir.kernel_redistribution(S, n))
    I = fmpq_mat(N, N)
    for i in range(N): I[i, i] = 1
    A = (I - P) * comb(n, 2)
    c, facs = fmpq_poly(A.charpoly()).factor()

    # entrywise check of the hand-derived operator A = T + (I-R12) + (I-R13) + (I-R23) on injective pairs (a,b)
    # (a = leaf at hub 0, b = leaf at hub 1; leaves are vertices 3..n-1); states of the graph model mapped to pairs
    def pair_of(g):
        a = [x for x in range(3, n) if (g[0] >> x) & 1]; b = [x for x in range(3, n) if (g[1] >> x) & 1]
        return (a[0], b[0])
    idx = {pair_of(g): i for i, g in enumerate(S)}
    leaves = list(range(3, n))
    H = [[fmpq(0)] * N for _ in range(N)]
    def add_(p, q, v): H[idx[p]][idx[q]] += v
    for (a, b), i in idx.items():
        # T = 1/2 sum_{x<y} (I - (xy)) applied as f -> f o (xy): row (a,b) takes f at ((xy)a,(xy)b)
        for x in leaves:
            for y in leaves:
                if x < y:
                    sw = lambda z: y if z == x else (x if z == y else z)
                    add_((a, b), (a, b), fmpq(1, 2)); add_((a, b), (sw(a), sw(b)), fmpq(-1, 2))
        add_((a, b), (a, b), fmpq(1)); add_((a, b), (a, b), fmpq(-1, 2)); add_((a, b), (b, a), fmpq(-1, 2))      # I - R12
        add_((a, b), (a, b), fmpq(1))
        for x in leaves:
            if x != b: add_((a, b), (x, b), fmpq(-1, t - 1))                                                  # I - R13
        add_((a, b), (a, b), fmpq(1))
        for y in leaves:
            if y != a: add_((a, b), (a, y), fmpq(-1, t - 1))                                                  # I - R23
    same = all(H[i][j] == A[i, j] for i in range(N) for j in range(N))
    ok &= same
    print(f"   hand-derived operator equals C(n,2)(I-P) entrywise: {same}")
    out = []; rational = True
    for f, m in facs:
        if f.degree() == 1:
            root = -fmpq(f[0]) / fmpq(f[1])
            out.append((root, m))
        else:
            rational = False; out.append((str(f), m))
    out.sort(key=lambda z: (isinstance(z[0], str), z[0] if not isinstance(z[0], str) else 0))
    nz = [r for r, m in out if not isinstance(r, str) and r != 0]
    amin = min(nz) if nz else None
    pred = fmpq(comb(t + 1, 2), t - 1)
    # proved spectrum (hand proof, Section 3b): a-values of C(n,2)(I-P) with multiplicities
    pred_list = [(fmpq(0), 1), (fmpq(t * (t + 1), 2 * (t - 1)), t - 1), (fmpq(t * t + 3 * t - 6, 2 * (t - 1)), t - 1),
                 (fmpq(t + 1), t * (t - 3) // 2), (fmpq(t + 3), (t - 1) * (t - 2) // 2)]
    pred_spec = {}
    for r, m in pred_list:
        if m > 0: pred_spec[r] = pred_spec.get(r, 0) + m
    got = {}
    for r, m in out:
        if not isinstance(r, str): got[r] = got.get(r, 0) + m
    spec_ok = (got == pred_spec)
    good = rational and amin == pred and sum(m for _, m in out) == N and spec_ok
    ok &= good
    print(f"k={k} t={t} n={n} N={N} time={time.time()-t0:.1f}s rational={rational} a_min={amin} pred={pred} match={good} spectrum_formula={spec_ok}")
    print("   eigenvalues of C(n,2)(I-P) with multiplicity:", [(str(r), m) for r, m in out])
print("RESULT: a_min = C(t+1,2)/(t-1) and the full spectrum {0, t(t+1)/(2(t-1)) x(t-1), (t^2+3t-6)/(2(t-1)) x(t-1), (t+1) x t(t-3)/2, (t+3) x (t-1)(t-2)/2} for p=(1,1,k), k=1..%d:" % K, ok)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
