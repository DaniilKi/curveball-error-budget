"""Item 13: three-hub blocks (hubs form a triangle, t leaves, hub c carries p_c leaves; degrees p_c+2, leaves 1).
Exact characteristic polynomial of C(n,2)(I - P) over Q (python-flint); reports irreducible factor degrees.
Result used in the paper: for p = (1,2,3) the factor of degree 2 is irreducible over Q => the eigenvalues are irrational,
so there is no closed form of the type a(t,j) of Lemma 4 for three-hub blocks."""
import sys
sys.path.insert(0, '.')
import independent_rebuild as ir
from math import comb
from flint import fmpq_mat, fmpq_poly, fmpq, fmpz_poly
def run(ps):
    t = sum(ps); deg = [p + 2 for p in ps] + [1] * t; n = len(deg)
    S = ir.realizations(deg); N = len(S)
    P = ir.to_mat(ir.kernel_redistribution(S, n))
    I = fmpq_mat(N, N)
    for k in range(N): I[k, k] = 1
    A = (I - P) * comb(n, 2)
    cp = fmpq_poly(A.charpoly())
    c, facs = cp.factor()
    return n, N, sorted((f.degree(), str(f), m) for f, m in facs)
bad = False
for ps in [(1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3), (1, 1, 3), (2, 2, 2), (0, 2, 3)]:
    n, N, facs = run(ps)
    print(ps, "n =", n, "states =", N, "factors (degree, poly, mult):", facs)
n, N, facs = run((1, 2, 3))
ok = any(d >= 2 for d, _, _ in facs)
print("RESULT: (1,2,3) has an irreducible factor of degree >= 2 over Q:", ok)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
