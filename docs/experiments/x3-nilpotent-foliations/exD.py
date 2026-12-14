"""X3 experiment (G5.2-3), research note 30.

Long point blowup runs with a short output line per ring (order e, Jordan type, gap delta = nu(D m) - nu(m), chart, division exponent, and a mark when a residue is nonzero): J_4 along nuC2 (30 steps), nuB2, nuA2 and an arc with value group Z. Note 30 Section 6.3.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
from hahn import gsub
def light(name,p,D,ser,steps):
    st=State(p,D,ser); out=[]
    for s in range(steps+1):
        if any(v is None for v in st.nuvals()): out.append("prec"); break
        e=st.e(); jt=jordan_type(st.linear(),p) if e==1 else None
        nm=gmin(st.nuvals()); nb=gmin([v for v in st.nu_b() if v is not None])
        out.append(f"R{s}:e={e},J={''.join(map(str,jt)) if jt else '-'},d={gstr(gsub(nb,nm))}~{gfloat(gsub(nb,nm)):.4f}")
        if e==0 or s==steps: break
        try: d=st.blowup()
        except Exception as ex: out.append("stop"); break
        out[-1]+=f"[{d['chart']},a={d['division_exponent']}{',res' if any(d['a'].values()) else ''}]"
    print("==",name); print("  "+"\n  ".join(out))
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]; D2=[z[1],z[2]**2,O,O]
light("J4 nuC2",p,J4,vals.nuC2(p,K=16),30)
light("J4 nuB2",p,J4,vals.nuB2(p,K=16),20)
light("J4 nuA2",p,J4,vals.nuA2(p,K=16),20)
light("J4 arcZ seed 3",p,J4,vals.arcZ(p,K=30,order=(1,2,3,4),seed=3),20)
