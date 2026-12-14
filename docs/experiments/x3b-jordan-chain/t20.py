import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Example 5.3.17: a dicritical blowup to a multiplicative field, p = 3, 5, 7

from jc import *
for p in (3,5,7):
    n=4; z=[V(p,n,i) for i in range(n)]; O=P(p,n)
    D=[O, z[0]*z[1], z[0]*z[2]*2+z[1], O]
    print("p",p,"pclosed",pclosed(D,p),"info",info(D,p))
    D1,a=blow(D,[0,1],0,{},p); print("  chart z1 a=",a,info(D1,p),D1)
    for r in range(1,p): print("  chart z1 res",r,info(blow(D,[0,1],0,{1:r},p)[0],p))
    D2,a=blow(D,[0,1],1,{},p); print("  chart z2 a=",a,info(D2,p))
