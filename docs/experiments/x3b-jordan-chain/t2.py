import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# which quadratic log fields in dimension 2 and 3 are p-closed

from jc import *
import random, itertools
p=5
rnd=random.Random(1)
# 2-dim and 3-dim log quadratic: which m are p-closed?
for n in (2,3):
    cnt=0; tot=0; ex=[]
    for trial in range(300 if n==3 else 625):
        if n==2:
            m=[[ (trial//(5**(2*v+w)))%5 for w in range(2)] for v in range(2)]
        else:
            m=[[rnd.randrange(p) for w in range(n)] for v in range(n)]
        D=logquad(m,p)
        if any(b.iszero() for b in D): continue
        tot+=1
        if pclosed(D,p):
            cnt+=1; ex.append(m)
    print(n,tot,cnt); print(ex[:12])
