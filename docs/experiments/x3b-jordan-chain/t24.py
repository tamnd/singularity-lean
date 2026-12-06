import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# tracing of a dimension 4 budget case to a point that is not flag adapted, argument m
import ast

from resolver2 import *
from linch import lin_change
p=5
def flagcheck(D):
    L=[b.linear_coeffs() for b in D]
    ch=jordan_basis(L,p); ch.sort(key=len,reverse=True)
    M=[v for c in ch for v in c]; D2=lin_change(D,M,p)
    # indices
    pos=0; okf=True; info_=[]
    for c in ch:
        idx=list(range(pos,pos+len(c))); pos+=len(c)
        for t,i in enumerate(idx):
            I=idx[t:]
            good=all(any(e[a] for a in I) for e in D2[i].t)
            if not good: okf=False; info_.append((i,I))
    return okf,[len(c) for c in ch],info_,D2
m=ast.literal_eval(sys.argv[1]); D=logquad(m,p)
seen=0
def walk(D,depth,path):
    global seen
    s=info(D,p)
    if ok(s) or depth>=4: return
    if "nilpotent" in s:
        f,typ,bad,D2=flagcheck(D)
        if not f and seen<3:
            seen+=1; print("non flag adapted nilpotent at",path,typ,bad,"\n   D in Jordan coords:",D2)
    D2,A,kind=choose_centre(D,p)
    for br,Df in branches(D2,A,p): walk(Df,depth+1,path+[(kind,tuple(A),br)])
walk(D,0,[])
