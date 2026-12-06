"""X3 experiment (G5.2-3), research note 30.

Proposition D on nuC2 and nuA2: J_4 at p = 5, two point blowups, the Jordan chain surface V(z_3, z_4) at R_2, then point blowups. Note 30 Section 6.5, checks.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
run("J4 nuC2, chain surface V(z3,z4) at R2 then points",p,J4,vals.nuC2(p,K=8),steps=8,centres=[None,None,[2,3]]+[None]*8,Nmax=4)
run("J4 nuA2, chain surface at R2 then points",p,J4,vals.nuA2(p),steps=8,centres=[None,None,[2,3]]+[None]*8,Nmax=4)
