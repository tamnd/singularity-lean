"""X3 experiment (G5.2-3), research note 30.

Check that a polynomial derivation D is p-closed, that is, D^p(z_j) b_k = D^p(z_k) b_j for all j and k.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, apply
def pclosed(D,p):
    n=len(D); Dp=[]
    for j in range(n):
        f=P.var(p,n,j)
        for _ in range(p): f=apply(D,f)
        Dp.append(f)
    for j in range(n):
        for k in range(n):
            if not (Dp[j]*D[k]-Dp[k]*D[j]).iszero(): return False
    return True
