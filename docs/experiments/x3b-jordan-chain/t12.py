import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# three degenerate log fields in dimension 3: the nilpotent branches of a point blowup

from jc import *
p=5
for m in ([[1,0,0],[2,2,1],[4,2,1]], [[1,0,0],[3,1,3],[0,1,3]], [[2,2,2],[4,4,4],[3,4,4]]):
    D=logquad(m,p)
    print("m",m,"D",D)
    import itertools
    for ch in range(3):
        others=[j for j in range(3) if j!=ch]
        for rs in itertools.product(range(p),repeat=2):
            Df,a=blow(D,[0,1,2],ch,dict(zip(others,rs)),p); s=info(Df,p)
            if "nilpotent J" in s: print(" chart",ch,"res",rs,"a",a,s,"\n   D'=",Df)
