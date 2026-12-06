"""X3 experiment (G5.2-3), research note 30.

The driver for all tables. run(name, p, D, arc, steps, centres, Nmax) prints, for each ring R_k of the sequence, the invariant iota = (e, gamma), the Jordan type of the linear part when e = 1, nu(m), nu(D m), the values of the coordinates and the field when it is small, and then the centre, chart, residues and division exponent of the next blowup. The list centres gives a coordinate centre for each step (None means the closed point).
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, jordan_type
from blow import State
from hahn import gstr, gfloat, S
from gamma import gamma
from pclosed import pclosed
import vals
from fractions import Fraction as Fr
def gmin(vs): return min(vs, key=gfloat)
def run(name,p,D,ser,steps=6,centres=None,Nmax=6,quiet=False):
    st=State(p,D,ser)
    print(f"=== {name}, p={p}, p-closed={pclosed(D,p)}")
    for s in range(steps+1):
        if any(v is None for v in st.nuvals()):
            print("  stop: precision exhausted"); break
        e=st.e()
        jt=jordan_type(st.linear(),p) if e==1 else None
        g=gamma(st.D,p,Nmax) if e>=1 else 0
        nm=gmin(st.nuvals()); nb=gmin([v for v in st.nu_b() if v is not None])
        size=sum(len(b.t) for b in st.D)
        print(f" R{s}: iota=({e},{g}) jordan={jt} nu(m)={gstr(nm)} nu(D m)={gstr(nb)} nu(z)={[gstr(v) for v in st.nuvals()]}" + (f" D={st.D}" if size<=10 else f" [D has {size} terms]"))
        if e==0 or s==steps: break
        try:
            d=st.blowup(None if centres is None else centres[s])
        except Exception as ex:
            print("  stop:",ex); break
        print(f"   blowup centre={d['centre']} chart={d['chart']} residues={d['a']} a={d['division_exponent']}")
    return st
def Z(p,n=4): return [P.var(p,n,i) for i in range(n)], P(p,n)
