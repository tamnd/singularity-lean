import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# helpers: kernels of the linear part matrix and random degenerate log fields

from jc import *
import random, itertools
p=5
def kernel(m,p):
    n=len(m); out=[]
    for t in itertools.product(range(p),repeat=n):
        if any(t) and all(sum(m[v][w]*t[w] for w in range(n))%p==0 for v in range(n)): out.append(t)
    return out
def saturated(m,p):
    # coefficients u_v * m_v ; common factor must be u_w (all other forms divisible by u_w and m_w nonzero allowed) or a common linear form
    n=len(m)
    for w in range(n):
        if all((v==w) or (all(m[v][x]%p==0 for x in range(n) if x!=w)) for v in range(n)): return False
    # common linear form l dividing all m_v (projectively equal nonzero forms or zero)
    rows=[tuple(r) for r in m if any(x%p for x in r)]
    if not rows: return False
    r0=rows[0]
    def prop(a,b): return all((a[i]*b[j]-a[j]*b[i])%p==0 for i in range(n) for j in range(n))
    if all(prop(r0,r) for r in rows) and len(rows)==n: return False
    return True
rnd=random.Random(3)
found=[]
n=3
for trial in range(4000):
    m=[[rnd.randrange(p) for w in range(n)] for v in range(n)]
    if not saturated(m,p): continue
    K=kernel(m,p)
    bad=[t for t in K if sum(1 for x in t if x)>=2]
    if not bad: continue
    D=logquad(m,p)
    if pclosed(D,p): found.append((m,bad[0]))
print(len(found)); 
for f in found[:10]: print(f)
