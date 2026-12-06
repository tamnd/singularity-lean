"""X3 experiment (G5.2-3), research note 30.

Check of the identity (uD)^(p-1)(u) = -u D^(p-1)(u^(p-1)) in the universal differential polynomial ring GF(p)[u, Du, D^2 u, ...] for p = 2, 3, 5, 7, 11 (Lemma 1.3 of note 30).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, apply
# universal check of (uD)^{p-1}(u) = - u D^{p-1}(u^{p-1}) in the differential polynomial ring
for p in [2,3,5,7,11]:
    n = p+1
    U = [P.var(p,n,i) for i in range(n)]
    D = [U[i+1] for i in range(n-1)] + [P(p,n)]
    uD = [U[0]*b for b in D]
    f = U[0]
    for _ in range(p-1): f = apply(uD, f)
    g = U[0]**(p-1)
    for _ in range(p-1): g = apply(D, g)
    g = -(U[0]*g)
    print(p, "identity holds:", (f-g).iszero(), "terms", len(f.t))
