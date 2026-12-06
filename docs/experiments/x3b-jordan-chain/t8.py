import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# the family J_4 + z_1 diag(a,b,c,d): chain sequence and all branches of the last centre, argument p

from jc import *
import itertools
from collections import Counter
p=int(sys.argv[1]) if len(sys.argv)>1 else 5
n=4; z=[V(p,n,i) for i in range(n)]
chain=[([2,3],2,3),([1,2],1,2),([0,1],0,1)]
def ok(s): return s=="smooth" or "non-nilpotent" in s
def final(D,A):
    bad=[]; tot=0
    for chh in A:
        others=[j for j in A if j!=chh]
        for rs in itertools.product(range(p),repeat=len(others)):
            Df,_=blow(D,A,chh,dict(zip(others,rs)),p); t=info(Df,p); tot+=1
            if not ok(t): bad.append((chh,rs,t))
    return tot,bad
for a,b,c,d in itertools.product(range(p),repeat=4):
    D0=[z[1]+z[0]*z[0]*a, z[2]+z[0]*z[1]*b, z[3]+z[0]*z[2]*c, z[0]*z[3]*d]
    if not pclosed(D0,p): continue
    D=D0
    for S,ch,other in chain: D,_=blow(D,S,ch,{},p)
    alpha=(a,b,c,d)
    A=[1,2,3] if alpha==(0,0,0,0) else [0,1,2,3]
    tot,bad=final(D,A)
    print(alpha, "centre",A,"branches",tot,"bad",len(bad), bad[:3])
