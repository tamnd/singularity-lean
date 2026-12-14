"""X3 experiment (G5.2-3), research note 30.

Proposition C and Proposition D on nuB2: J_4 at p = 5, two point blowups, the blowup of the Jordan chain surface V(w_3, w_4) at R_2, then point blowups. Note 30 Section 6.5, checks.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
run("J4 nuB2, surface centre V(w3,w4) at R2, then points",p,J4,vals.nuB2(p,K=14),steps=9,centres=[None,None,[2,3]]+[None]*7,Nmax=5)
