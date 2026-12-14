import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# the family J_4 + z_1 diag(a,b,c,d): chain sequence and ties of the p-closed members, argument p

from jc import *
import itertools
from collections import Counter
p=int(sys.argv[1]) if len(sys.argv)>1 else 5
n=4; z=[V(p,n,i) for i in range(n)]
chain=[([2,3],2,3),([1,2],1,2),([0,1],0,1)]
summary=Counter()
for a,b,c,d in itertools.product(range(p),repeat=4):
    D0=[z[1]+z[0]*z[0]*a, z[2]+z[0]*z[1]*b, z[3]+z[0]*z[2]*c, z[0]*z[3]*d]
    if not pclosed(D0,p): continue
    D=D0; notes=[]
    for S,ch,other in chain:
        for r in range(1,p):
            s=info(blow(D,S,ch,{other:r},p)[0],p)
            if not(s=="smooth" or "non-nilpotent" in s): notes.append(("tie",S,r,s))
        s=info(blow(D,S,other,{},p)[0],p)
        if not(s=="smooth" or "non-nilpotent" in s): notes.append(("other",S,s))
        D,_=blow(D,S,ch,{},p)
    s=info(D,p)
    lin=[ [b.linear_coeffs()[j] if hasattr(b,'linear_coeffs') else None for j in range(n)] for b in D]
    bad=[]
    for chh in [1,2,3]:
        others=[j for j in [1,2,3] if j!=chh]
        for rs in itertools.product(range(p),repeat=2):
            Df,_=blow(D,[1,2,3],chh,dict(zip(others,rs)),p); t=info(Df,p)
            if not(t=="smooth" or "non-nilpotent" in t): bad.append((chh,rs,t))
    key=(s, len(notes)>0, len(bad))
    summary[key]+=1
    if notes or bad: print((a,b,c,d), "after chain:",s, "notes",notes[:3], "bad final",bad[:4])
print(summary)
