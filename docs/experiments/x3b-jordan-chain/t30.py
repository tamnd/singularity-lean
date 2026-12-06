import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# trace exceptional case (ii) of Theorem 4.2 of note 37 (handbook Theorem 5.3.16): p=5, K=2, D=[z1+z0^3, z2+2 z0^2 z1, z3, 0]

from jc import *
from resolver3 import *
p=5; n=4; z=[V(p,n,i) for i in range(n)]; O=z[0]*0
D=[z[1]+z[0]*z[0]*z[0], z[2]+z[0]*z[0]*z[1]*2, z[3], O]
print("pclosed",pclosed(D,p),info(D,p))
for S,ch in (([2,3],2),([1,2],1),([0,1],0)):
    D,a=blow(D,S,ch,{},p); print("chain",S,ch,"a",a,info(D,p))
print("log field:",[str(b) for b in D])
D1,a=blow(D,[0,1,2,3],0,{},p); print("toric pt",a,info(D1,p))
bad=[]
for rs in itertools.product(range(p),repeat=3):
    for ch in range(4):
        oth=[j for j in range(4) if j!=ch]
        D2,a=blow(D1,[0,1,2,3],ch,dict(zip(oth,rs)),p); s=info(D2,p)
        if not ok(s): bad.append((ch,rs,s,[str(b) for b in D2]))
print("bad branches after K point blowups:",len(bad))
for b in bad[:6]: print(b)
for b in bad:
    if b[0]==0:
        Db=blow(D1,[0,1,2,3],0,{1:4,2:3,3:0},p)[0]
        print("pclosed bad point",pclosed(Db,p))
        st={}
        try:
            r=resolve3(Db,p,0,7,st,4000); print("resolve3:",r,{a:c for a,c in st.items() if a!='failex'},st.get('failex',''))
        except Budget: print("budget",{a:c for a,c in st.items() if a!='failex'})
