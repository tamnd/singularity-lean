import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields in dimension 4: branch search with resolver3, arguments N seed maxdepth budget

from resolver3 import *
from pclosed import pclosed
import random
exec(open(os.path.join(_HERE, 't3.py')).read().split("rnd=random")[0])
p=5; n=4; N=int(sys.argv[1]); rnd=random.Random(int(sys.argv[2])); maxd=int(sys.argv[3]); bud=int(sys.argv[4])
out={'resolved':0,'fail':0,'budget':0}; kinds={}
for trial in range(N):
    t=[rnd.randrange(p) for _ in range(n)]
    if sum(1 for x in t if x)<2: continue
    m=[]; k=next(i for i in range(n) if t[i]); ik=pow(t[k],p-2,p)
    for v in range(n):
        r=[rnd.randrange(p) for _ in range(n)]
        s=sum(r[w]*t[w] for w in range(n) if w!=k)%p; r[k]=(-s*ik)%p; m.append(r)
    if not saturated(m,p): continue
    D=logquad(m,p)
    if not pclosed(D,p): continue
    st={}
    try:
        r=resolve3(D,p,0,maxd,st,bud)
        if r: out['resolved']+=1
        else: out['fail']+=1; print("FAIL",m,st['failex'],flush=True)
    except Budget:
        out['budget']+=1; print("BUDGET",m,{a:b for a,b in st.items() if a!='failex'},flush=True)
    for a in ('chain','log','point','singsub','invsing','inv','chain-noninv'): kinds[a]=kinds.get(a,0)+st.get(a,0)
print(out,kinds,flush=True)
