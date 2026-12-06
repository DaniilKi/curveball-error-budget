"""TV equality criterion for the binomial time change (hardening, item 6).

Claim (hand proof, Prop. in revised paper): for t >= 1 and a start x,
  TV_n(x,t) = sum_j w_j TV_core(x,j)   iff   for every state y the numbers (P_core^j(x,y) - pi(y)), 0<=j<=t, are
  all >= 0 or all <= 0   (the weights w_j = C(t,j) a^j (1-a)^(t-j) are all positive for 0<a<1).
This script verifies the equivalence exactly (python-flint rationals) on every peelable sequence with a core of
3..40 states, n<=7, t<=6, every start; and reports the smallest strict-inequality example.
"""
import sys
from math import comb
sys.path.insert(0, '.')
import independent_rebuild as ir
from flint import fmpq, fmpq_mat

def tv(vec):  # vec: list of signed differences
    return sum(abs(v) for v in vec) / 2

n_checked = 0; n_eq = 0; n_strict = 0; fails = 0
smallest = None
for n in range(4, 8):
    for deg in ir.graphical_sequences(n):
        pv = ir.peel_once(deg)
        if pv is None: continue
        v, drest = pv
        core = ir.realizations(drest)
        N = len(core)
        if N < 2 or N > 40: continue
        m = n - 1
        alpha = fmpq(comb(m, 2), comb(n, 2))
        Pc = ir.to_mat(ir.kernel_redistribution(core, m))
        pw = [fmpq_mat(N, N)]
        for k in range(N): pw[0][k, k] = 1
        for j in range(6): pw.append(pw[-1] * Pc)
        u = fmpq(1, N)
        for t in range(1, 7):
            w = [fmpq(comb(t, j)) * alpha ** j * (1 - alpha) ** (t - j) for j in range(t + 1)]
            for x in range(N):
                diffs = [[pw[j][x, y] - u for y in range(N)] for j in range(t + 1)]
                mix = sum(w[j] * tv(diffs[j]) for j in range(t + 1))
                exact = tv([sum(w[j] * diffs[j][y] for j in range(t + 1)) for y in range(N)])
                consistent = all(all(diffs[j][y] >= 0 for j in range(t + 1)) or all(diffs[j][y] <= 0 for j in range(t + 1)) for y in range(N))
                n_checked += 1
                if (exact == mix) != consistent:
                    fails += 1; print("FAIL criterion", deg, t, x)
                if exact == mix: n_eq += 1
                else:
                    n_strict += 1
                    key = (n, N, t)
                    if smallest is None or key < smallest[0]:
                        smallest = (key, deg, x, exact, mix)
print(f"checked {n_checked} (sequence, t, start) triples: equality {n_eq}, strict {n_strict}; criterion failures {fails}")
if smallest:
    (n, N, t), deg, x, a, b = smallest
    print(f"smallest strict example (by n, core size, t): d={deg} n={n} core states={N} t={t} start={x}: TV={a} < mixture={b}")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
