import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# realizability: type (4) fields D(z_i)=z_{i+1}+c_i z0^K z_i (c_4=0, alpha=0, ord psi_4 > K); which are p-closed,
# and do any hit the exceptional residue vectors of Theorem 4.2 of note 37 (handbook Theorem 5.3.16)?

from jc import *
import itertools
def exc(K,c,p):
    t=tuple((-x)%p for x in c[:3]); t2,t3,t4=t; inv=lambda a: pow(a,p-2,p)
    if K%p==(-1)%p and t3==0 and t4==0 and t2: return "i"
    if K%p==(-inv(2))%p and t4==0 and t2 and t3==(-t2*inv(2))%p: return "ii"
    if K%p==(-inv(3))%p and t2 and t3 and t4 and t4==(-(1+K)*t2-t3)%p and (4*t2*t2+9*t2*t3+9*t3*t3)%p==0: return "iii"
    return None
p=int(sys.argv[1]); K=int(sys.argv[2]); n=4; z=[V(p,n,i) for i in range(n)]
x=z[0]
for _ in range(K-1): x=x*z[0]
sols=[]
for c in itertools.product(range(p),repeat=3):
    if not any(c): continue
    D=[z[1]+x*z[0]*c[0], z[2]+x*z[1]*c[1], z[3]+x*z[2]*c[2], z[3]*0]
    if pclosed(D,p): sols.append((c,exc(K,c+(0,),p)))
print("p",p,"K",K,"p-closed:",len(sols),sols,flush=True)
