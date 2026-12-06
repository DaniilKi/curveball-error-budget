"""Generate the spectral-projection certificate of the eleven-label example for Lean (lean/Numerics18b.lean).

Builds P18 exactly as lean/Numerics18b.lean defines it (Q1 from the Lemma-4 formula on 2-subsets of {0,1,2,3},
Q2 from the Lemma-4 formula for block (3,1), P = (1-3/11-2/11) Id + 3/11 (Q1 x Id) + 2/11 (Id x Q2)), computes the six
spectral projections E_k = prod_{j != k} (P - lam_j)/(lam_k - lam_j) with python-flint rationals, VERIFIES in Python
  P E_k = lam_k E_k = E_k P,  sum E_k = Id,  trace E_k = multiplicity,  and TV(92) <= 1/100 < TV(91),
and writes the tables as Lean source to the file given as argv[1] (a fragment pasted into Numerics18b.lean).
Prints PASS / FAIL; exit code non-zero on failure.
"""
import sys
from flint import fmpq, fmpq_mat

pr = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def share(s, t): return len(set(pr[s]) & set(pr[t]))
Q1 = [[(fmpq(12) + fmpq(1, 6) if s == t else (fmpq(2, 3) if share(s, t) == 1 else fmpq(1, 6))) / 15 for t in range(6)] for s in range(6)]
Q2 = [[(fmpq(8) + fmpq(1, 3) if s == t else fmpq(5, 6)) / 10 for t in range(3)] for s in range(3)]
idx = lambda a, b: 3 * a + b
P = fmpq_mat(18, 18)
for a in range(6):
    for b in range(3):
        for a2 in range(6):
            for b2 in range(3):
                v = (fmpq(1) - fmpq(3, 11) - fmpq(2, 11)) * (1 if (a, b) == (a2, b2) else 0)
                if b == b2: v += fmpq(3, 11) * Q1[a][a2]
                if a == a2: v += fmpq(2, 11) * Q2[b][b2]
                P[idx(a, b), idx(a2, b2)] = v
I = fmpq_mat(18, 18)
for k in range(18): I[k, k] = 1
lams = [fmpq(1), fmpq(21, 22), fmpq(52, 55), fmpq(51, 55), fmpq(9, 10), fmpq(97, 110)]
mults = [1, 2, 3, 2, 6, 4]
E = []
for k, lk in enumerate(lams):
    M = I
    for j, lj in enumerate(lams):
        if j != k:
            M = M * (P - I * lj) * (1 / (lk - lj))
    E.append(M)
ok = True
def chk(c, m):
    global ok
    if not c: ok = False; print("FAIL:", m)
S = fmpq_mat(18, 18)
for k in range(6):
    chk(P * E[k] == E[k] * lams[k], f"P E_{k}")
    chk(E[k] * P == E[k] * lams[k], f"E_{k} P")
    chk(sum(E[k][i, i] for i in range(18)) == mults[k], f"trace E_{k}")
    S = S + E[k]
chk(S == I, "sum E = Id")
chk(all(P[i, j] >= 0 for i in range(18) for j in range(18)), "nonneg")
chk(all(sum(P[i, j] for j in range(18)) == 1 for i in range(18)), "rows")
def tv(t, x):
    return sum(abs(sum(lams[k] ** t * E[k][x, y] for k in range(6)) - fmpq(1, 18)) for y in range(18)) / 2
tv91 = [tv(91, x) for x in range(18)]; tv92 = [tv(92, x) for x in range(18)]
chk(all(v <= fmpq(1, 100) for v in tv92), "TV(92) <= 1/100 from every start")
chk(max(tv91) > fmpq(1, 100), "TV(91) > 1/100 for some start")
print("TV(91) max =", float(max(tv91)), " TV(92) max =", float(max(tv92)))
def lit(q):
    q = fmpq(q)
    p, d = int(q.p), int(q.q)
    if d == 1: return f"({p} : ℚ)"
    return f"({p} / {d} : ℚ)"
out = []
for k in range(6):
    out.append(f"/-- spectral projection for the eigenvalue number {k} -/")
    out.append(f"def E{k}tab : Matrix (Fin 18) (Fin 18) ℚ := !![")
    for i in range(18):
        out.append("  " + ", ".join(lit(E[k][i, j]) for j in range(18)) + (";" if i < 17 else ""))
    out.append("]")
    out.append("")
open(sys.argv[1], "w", encoding="utf8").write("\n".join(out))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
