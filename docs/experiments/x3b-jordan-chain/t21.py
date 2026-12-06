import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Corollary 5.3.13: the ties of Proposition 5.2.27 by point blowups and by V(b,c,d)

from jc import *
import itertools
for p in (5,7):
    Q=logquad([[0,2,-1,0],[0,-1,1,0],[0,0,-1,1],[0,0,0,-1]],p)
    print("p",p,"pclosed",pclosed(Q,p),info(Q,p))
    cnt={}
    for ch in range(4):
        others=[j for j in range(4) if j!=ch]
        for rs in itertools.product(range(p),repeat=3):
            Df,a=blow(Q,[0,1,2,3],ch,dict(zip(others,rs)),p); s=info(Df,p)
            key=("tie" if any(rs) else "toric",ch,s if not s.startswith("e=1 non") else "mult",a)
            cnt[key]=cnt.get(key,0)+1
            if ch==0 and not any(rs): print("  chart a toric:",Df)
    for k,v in sorted(cnt.items()): print(" ",k,v)
    # blowup of V(b,c,d)
    bad=0
    for ch in (1,2,3):
        others=[j for j in (1,2,3) if j!=ch]
        for rs in itertools.product(range(p),repeat=2):
            s=info(blow(Q,[1,2,3],ch,dict(zip(others,rs)),p)[0],p)
            if not(s=="smooth" or "non-nil" in s): bad+=1
    print("  V(b,c,d) bad branches",bad)
