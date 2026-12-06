"""X3 experiment (G5.2-3), research note 30.

Point blowup run of J_4 at p = 5 along nuC2 with the full output of run2 (9 steps). Note 30 Section 6.3.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
run("J4 nuC2 points",p,J4,vals.nuC2(p,K=8),steps=9,Nmax=4)
