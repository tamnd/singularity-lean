"""X3 experiment (G5.2-3), research note 30.

Point blowup runs (12 steps) of J_4 and of D_2 = z_2 d_1 + z_3^2 d_2 at p = 5 along nuA2, nuB2 and nuC2. Note 30 Section 6.3.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
D2=[z[1],z[2]**2,O,O]
for nm,V in [("nuA2 N(1,3)",vals.nuA2(p,K=12)),("nuB2 Z(2,2)",vals.nuB2(p,K=12)),("nuC2 N(2,2)",vals.nuC2(p,K=12))]:
    run("J4, "+nm,p,J4,V,steps=12)
    run("D2=z2d1+z3^2d2, "+nm,p,D2,V,steps=12)
