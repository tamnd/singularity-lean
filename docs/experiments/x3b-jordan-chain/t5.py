import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Theorem 5.3.12: J_4 along the test valuations of experiment X3, chain centres then V(u2,u3,u4)

from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
cent=[[2,3],[1,2],[0,1],[1,2,3]]+[None]*3
for nm,ser in [("nuA2",vals.nuA2(p)),("nuB",vals.nuB(p)),("nuB2",vals.nuB2(p)),("nuC2",vals.nuC2(p,K=8)),("nuP",vals.nuP(p)),("arcZ",vals.arcZ(p)),("nuG",vals.nuG(p))]:
    run("J4 "+nm+" chain centres then V(u2,u3,u4)",p,J4,ser,steps=5,centres=cent,Nmax=3)
