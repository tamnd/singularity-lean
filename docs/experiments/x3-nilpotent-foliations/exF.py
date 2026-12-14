"""X3 experiment (G5.2-3), research note 30.

Proposition C and Proposition D on nuP (intended N(2,2)): J_4 at p = 5 with point blowups only (12 steps), then the run with the Jordan chain surface at R_2. Note 30 Sections 6.4 and 6.5.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
run("PropC J4 nuP (N(2,2)), points only",p,J4,vals.nuP(p),steps=12,Nmax=4)
run("PropC J4 nuP, surface V(w3,w4) at R2 then points",p,J4,vals.nuP(p),steps=5,centres=[None,None,[2,3],None,None,None],Nmax=4)
