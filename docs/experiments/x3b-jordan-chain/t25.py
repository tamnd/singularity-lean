import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Example 5.3.18: coordinate centres after small linear changes

from resolver import *
from linch import lin_change
import itertools
p=5; n=4; u=[V(p,n,i) for i in range(n)]
D=[u[1]+u[0]*u[1], u[2]*u[2]*2+u[1]*u[2]*2-u[1]*u[1]+u[0]*u[2]*2+u[0]*u[1], -(u[2]*u[2])-u[1]*u[2]*2-u[0]*u[2], -(u[2]*u[3])-u[0]*u[3]]
from pclosed import pclosed
print("pclosed",pclosed(D,p),info(D,p))
# try linear changes y = M u with M unipotent-ish small, and centres V(y_B)
best=[]
mats=[]
for a,b,c in itertools.product(range(p),repeat=3):
    # y0=u0, y1=u1, y2 = u2 + a u0 + b u1, y3 = u3 + c u2
    M=[[1,0,0,0],[0,1,0,0],[a,b,1,0],[0,0,c,1]]; mats.append(((a,b,c),M))
for lab,M in mats:
    D2=lin_change(D,M,p)
    for size in (2,3,4):
        for B in itertools.combinations(range(n),size):
            bad=0; inv=all(all(any(e[x] for x in B) for e in D2[i].t) for i in B)
            for br,Df in branches(D2,list(B),p):
                if not ok(info(Df,p)): bad+=1
            if bad==0: best.append((lab,B,inv))
print(len(best)); print(best[:20])
