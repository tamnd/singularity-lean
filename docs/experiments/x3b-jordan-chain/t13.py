import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# the bad points of t12.py: chain centre blowup with ties

from jc import *
import itertools
p=5
u=lambda i:V(p,3,i)
def ok(s): return s=="smooth" or "non-nilpotent" in s
Ds={"ex1c1":[-(u(0)*u(2))-u(0)*u(0), u(1)*u(2)+u(0)*u(1)*2, u(0)+u(0)*u(2)*2],
    "ex2c1":[u(0)*u(2)*2-u(0)*u(0)*2, -(u(1)*u(2)*2)-u(0)*u(1)*2, u(0)+u(0)*u(2)*2],
    "ex3c1":[-(u(0)*u(2)*2)-u(0)*u(0)*2, -(u(1)*u(2))-u(0)*u(1), u(0)-u(0)*u(2)]}
for name,D in Ds.items():
    print(name,"pclosed",pclosed(D,p))
    # chain centre V(u0,u2): chart u2 (lower link z1=u2) with ties, and chart u0
    for r in range(1,p): print("  tie r",r,info(blow(D,[0,2],2,{0:r},p)[0],p))
    print("  chart u0:",info(blow(D,[0,2],0,{},p)[0],p))
    G,a=blow(D,[0,2],2,{},p); print("  chart u2 a",a,info(G,p),G)
    # then point blowup of G at all branches
    bad=[]
    for ch in range(3):
        others=[j for j in range(3) if j!=ch]
        for rs in itertools.product(range(p),repeat=2):
            s=info(blow(G,[0,1,2],ch,dict(zip(others,rs)),p)[0],p)
            if not ok(s): bad.append((ch,rs,s))
    print("  point blowup of G bad:",bad)
    bad=[]
    for ch in (0,2):
        o=2-ch
        for r in range(p):
            s=info(blow(G,[0,2],ch,{o:r},p)[0],p)
            if not ok(s): bad.append((ch,r,s))
    print("  blowup V(u0,u2) of G bad:",bad)
