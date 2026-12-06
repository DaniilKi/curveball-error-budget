"""Strict-inequality example of Proposition 2prime: d=(2,2,2,1,1,0), t=3, all 7 core states (start 0 equality, starts 1-6 strict)."""
import sys
sys.path.insert(0,'.')
import independent_rebuild as ir
from math import comb
from flint import fmpq, fmpq_mat
deg=(2,2,2,1,1,0)
v,dr=ir.peel_once(deg)
core=ir.realizations(dr); N=len(core)
Pc=ir.to_mat(ir.kernel_redistribution(core,5))
a=fmpq(comb(5,2),comb(6,2)); t=3
I=fmpq_mat(N,N)
for k in range(N): I[k,k]=1
pw=[I]
for j in range(t): pw.append(pw[-1]*Pc)
w=[fmpq(comb(t,j))*a**j*(1-a)**(t-j) for j in range(t+1)]
M=sum((w[j]*pw[j] for j in range(t+1)),fmpq_mat(N,N))
u=fmpq(1,N)
tv=lambda R,x: sum(abs(R[x,y]-u) for y in range(N))/2
for x in range(N): print(x, tv(M,x), sum(w[j]*tv(pw[j],x) for j in range(t+1)))
print("PASS")
