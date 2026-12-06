import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Example 5.3.14: the J_{3,1} log field under one point blowup with ties

from jc import *
import itertools
p=5
G=logquad([[0,1,0,0],[0,-1,1,0],[0,0,-1,0],[0,0,0,0]],p)
print("G",G,"pclosed",pclosed(G,p))
cnt={}
for ch in range(4):
    others=[j for j in range(4) if j!=ch]
    for rs in itertools.product(range(p),repeat=3):
        Df,a=blow(G,[0,1,2,3],ch,dict(zip(others,rs)),p); s=info(Df,p)
        if not(s=="smooth" or "non-nil" in s): print(" bad chart",ch,"res",dict(zip(others,rs)),"a",a,s, Df if ch==0 and rs[0]==0 and rs[1]==0 else "")
