import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate p-closed quadratic log fields in dimension 3 and 4: bad branches after one point blowup

from jc import *
import random, itertools
exec(open(os.path.join(_HERE, 't3.py')).read().split("rnd=random")[0])
p=5; rnd=random.Random(11)
for n in (3,4):
    cnt=0; badfields=0
    for trial in range(6000 if n==3 else 3000):
        m=[[rnd.randrange(p) for w in range(n)] for v in range(n)]
        if not saturated(m,p): continue
        K=kernel(m,p)
        if not [t for t in K if sum(1 for x in t if x)>=2]: continue
        D=logquad(m,p)
        if not pclosed(D,p): continue
        cnt+=1; bad=[]
        for ch in range(n):
            others=[j for j in range(n) if j!=ch]
            for rs in itertools.product(range(p),repeat=n-1):
                Df,a=blow(D,list(range(n)),ch,dict(zip(others,rs)),p); s=info(Df,p)
                if not(s=="smooth" or "non-nilpotent" in s): bad.append((ch,rs,s))
        if bad:
            badfields+=1
            if badfields<=4: print(n,m,K[:3],bad[:3])
    print("n",n,"degenerate p-closed fields",cnt,"with bad point-blowup branch",badfields)
