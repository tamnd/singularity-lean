import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields: branch search, arguments n N seed maxdepth

from resolver import *
from pclosed import pclosed
import random
exec(open(os.path.join(_HERE, 't3.py')).read().split("rnd=random")[0])
p=5; n=int(sys.argv[1]); N=int(sys.argv[2]); rnd=random.Random(int(sys.argv[3]))
tot={}; found=0; fails=[]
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
    found+=1; st={}; r=resolve(D,p,0,int(sys.argv[4]),st)
    for a,b in st.items():
        if a!='failex': tot[a]=tot.get(a,0)+b
    if not r: fails.append((m,st['failex'][:2]))
print("fields",found,"stats",tot,"failed fields",len(fails))
for f in fails[:5]: print(f)
