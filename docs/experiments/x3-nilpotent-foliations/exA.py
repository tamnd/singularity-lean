"""X3 experiment (G5.2-3), research note 30.

Point blowup runs of J_4 at p = 5 along the older arcs nuA (intended N(1,3)) and nuB (intended Z(2,2)). Note 30 Section 6.3.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
run("E1 J4, nuA N(1,3)",p,J4,vals.nuA(p,K=9),steps=8)
run("E2 J4, nuB Z(2,2)",p,J4,vals.nuB(p,K=7),steps=8)
run("E3 J4, nuC N(2,2)",p,J4,vals.nuC(p,K=6),steps=8)
