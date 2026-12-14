"""X3 experiment (G5.2-3), research note 30.

Check of Hochschild's formula (uD)^p(f) = u^p D^p(f) + (uD)^(p-1)(u) D(f) in the universal differential polynomial ring with two differential indeterminates u and f, for p = 2, 3, 5, 7 (Lemma 1.3 of note 30).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, apply
# universal check of Hochschild: (uD)^p(f) = u^p D^p(f) + (uD)^{p-1}(u) D(f)
for p in [2,3,5,7]:
    m = p+1; n = 2*m
    U = [P.var(p,n,i) for i in range(m)]; F = [P.var(p,n,m+i) for i in range(m)]
    D = [U[i+1] for i in range(m-1)] + [P(p,n)] + [F[i+1] for i in range(m-1)] + [P(p,n)]
    uD = [U[0]*b for b in D]
    lhs = F[0]
    for _ in range(p): lhs = apply(uD, lhs)
    a = U[0]
    for _ in range(p-1): a = apply(uD, a)
    rhs = U[0]**p * F[p] + a*F[1]
    print(p, (lhs-rhs).iszero())
