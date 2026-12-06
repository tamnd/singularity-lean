"""X3 experiment (G5.2-3), research note 30.

Problem 1 of note 30 Section 1.4. For p = 5 and D = J_4 = z_2 d_1 + z_3 d_2 + z_4 d_3, it computes c_{uD} for u = 1 + z_1 by Hochschild's formula. The result is a nonzero polynomial of order 2, while c_D = 0. So the naive second entry ord(c_1) of note 02 depends on the choice of the saturation.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, apply
p=5; n=4
z=[P.var(p,n,i) for i in range(n)]
D=[z[1],z[2],z[3],P(p,n)]
def Dp(D,f,k):
    for _ in range(k): f=apply(D,f)
    return f
# c for D: D^5(z1)
print("D^5(z_j):",[Dp(D,z[j],5).iszero() for j in range(4)])
u=1+z[0]
cu=-(Dp(D,u**(p-1),p-1))
print("c_{uD} =",cu, " ord", cu.ord())
# check directly: (uD)^p = c_{uD} * uD on coordinates
uD=[u*b for b in D]
for j in range(3):
    lhs=Dp(uD,z[j],p); rhs=cu*uD[j]
    print("check j",j,(lhs-rhs).iszero())
