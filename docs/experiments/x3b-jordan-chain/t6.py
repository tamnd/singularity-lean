import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# the family J_4 + z_1 diag(a,b,c,d): its p-closed members for p = 5, 7

from jc import *
import itertools
for p in (5,7):
    n=4; z=[V(p,n,i) for i in range(n)]
    sols=[]
    for a,b,c,d in itertools.product(range(p),repeat=4):
        D=[z[1]+z[0]*z[0]*a, z[2]+z[0]*z[1]*b, z[3]+z[0]*z[2]*c, z[0]*z[3]*d]
        if pclosed(D,p): sols.append((a,b,c,d))
    print(p,len(sols),sols[:40])
