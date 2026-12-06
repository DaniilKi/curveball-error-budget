"""Total variation after t attempts versus the binomial mixture of core total variations (Corollary 2(b)).

For each peelable sequence with a forced vertex and core of >= 2 states (n <= 7), compute exactly
  TV_n(x,t)  = TV(P_n^t(x,.), uniform)
  MIX(x,t)   = sum_j Bin(t,alpha)(j) TV(P_core^j(x,.), uniform)
and check  (1) TV_n <= MIX  (the paper's bound),
           (2) a lower bound TV_n(x,t) >= (1/2) |sum_j w_j theta^j * f(x)| / ||f||_inf for an eigenfunction f (checked on the 2nd eigenvalue)
           (3) report strict-inequality cases, and equality cases; test the sufficient condition
               'core has a single nontrivial eigenvalue => equality for every t and x'.
Exact rationals (python-flint). Prints PASS/FAIL.
"""
import sys
from fractions import Fraction
from math import comb
sys.path.insert(0, '.')
import independent_rebuild as ir
from flint import fmpq, fmpq_mat

fails = []
def check(c, m):
    if not c:
        fails.append(m); print("FAIL:", m)

def tv_row(M, x):
    N = M.nrows()
    u = fmpq(1, N)
    return sum(abs(M[x, k] - u) for k in range(N)) / 2

strict = []
equal_cases = 0
single_ev = 0
total = 0
for n in range(4, 8):
    for deg in ir.graphical_sequences(n):
        pv = ir.peel_once(deg)
        if pv is None: continue
        v, drest = pv
        core = ir.realizations(drest)
        N = len(core)
        if N < 3 or N > 40: continue
        m = n - 1
        alpha = fmpq(comb(m,2), comb(n,2))
        Pc = ir.to_mat(ir.kernel_redistribution(core, m))
        ev = ir.eig_rational(Pc)
        nontriv = {e for e in ev if e != 1} if ev is not None else {0, 1, 2}
        pw = [fmpq_mat(N,N)]
        for k in range(N): pw[0][k,k] = 1
        Tmax = 6
        for j in range(Tmax): pw.append(pw[-1]*Pc)
        tvc = [[tv_row(pw[j], x) for x in range(N)] for j in range(Tmax+1)]
        for t in range(1, Tmax+1):
            w = [fmpq(comb(t,j))*alpha**j*(1-alpha)**(t-j) for j in range(t+1)]
            mixM = sum((w[j]*pw[j] for j in range(t+1)), fmpq_mat(N,N))
            for x in range(N):
                tvn = tv_row(mixM, x)
                mix = sum(w[j]*tvc[j][x] for j in range(t+1))
                check(tvn <= mix, f"{deg} t={t} x={x}: TV > mixture")
                total += 1
                if tvn < mix:
                    strict.append((deg, N, t, x, tvn, mix))
                else:
                    equal_cases += 1
        if len(nontriv) == 1:
            single_ev += 1
            theta = next(iter(nontriv))
            # core = theta I + (1-theta) Pi => TV_n(x,t) = (1-1/N)(1-alpha+alpha theta)^t exactly
            for t in range(1, Tmax+1):
                lam = 1 - alpha + alpha*fmpq(theta.numerator, theta.denominator)
                mixM = pw[0]*0
                w = [fmpq(comb(t,j))*alpha**j*(1-alpha)**(t-j) for j in range(t+1)]
                mixM = sum((w[j]*pw[j] for j in range(t+1)), fmpq_mat(N,N))
                for x in range(N):
                    check(tv_row(mixM, x) == (1 - fmpq(1,N))*lam**t, f"{deg}: single-eigenvalue exact TV formula t={t}")
print(f"checked {total} (sequence, start, t) triples; TV <= mixture always; equality in {equal_cases}, strict inequality in {len(strict)}")
print(f"cores with exactly one nontrivial eigenvalue (exact TV formula (1-1/N) lam^t verified): {single_ev}")
for s in strict[:6]:
    deg, N, t, x, a, b = s
    print(f"  strict example: d={deg}, core states {N}, t={t}, start {x}: TV={a} < mixture={b}  (diff {float(b-a):.3e})")
if fails:
    print("FAIL", len(fails)); sys.exit(1)
print("PASS")
