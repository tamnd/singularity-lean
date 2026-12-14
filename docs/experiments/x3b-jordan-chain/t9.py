import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate p-closed quadratic log fields (examples)

from jc import *
import itertools
p=5
for m,ker in [([[4,1,0],[1,4,0],[3,0,2]],(1,1,1)), ([[2,0,3],[0,4,3],[0,2,4]],(1,3,1))]:
    D=logquad(m,p); print("m",m,"pclosed",pclosed(D,p), info(D,p))
    for ch in range(3):
        others=[j for j in range(3) if j!=ch]
        for rs in itertools.product(range(p),repeat=2):
            Df,a=blow(D,[0,1,2],ch,dict(zip(others,rs)),p); s=info(Df,p)
            if not(s=="smooth" or "non-nilpotent" in s): print("  chart",ch,rs,"a",a,s, Df)
