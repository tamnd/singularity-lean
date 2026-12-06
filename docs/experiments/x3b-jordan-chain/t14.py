import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields in dimension 3: systematic runs, argument p

from jc import *
import random, itertools
exec(open(os.path.join(_HERE, 't3.py')).read().split("rnd=random")[0])
p=int(sys.argv[1]) if len(sys.argv)>1 else 5; rnd=random.Random(11)
def ok(s): return s=="smooth" or "non-nilpotent" in s
def branches(D,A):
    for ch in A:
        others=[j for j in A if j!=ch]
        for rs in itertools.product(range(p),repeat=len(others)):
            yield ch,rs,blow(D,A,ch,dict(zip(others,rs)),p)[0]
def logm(G):
    # G[v] = u_v * f_v ; return linear part matrix of f_v (requires divisibility)
    n=len(G); m=[]
    for v in range(n):
        f=G[v].divvar(v,1); m.append(f.linear_coeffs())
    return m
def solve_log(G):
    n=len(G); m=logm(G)
    S=[w for w in range(n) if all(m[v][w]%p==0 for v in range(n))]
    K=kernel(m,p); nondeg=all(all(t[w]==0 for w in range(n) if w not in S) for t in K)
    A=[w for w in range(n) if w not in S]
    bad=[(ch,rs,info(Df,p)) for ch,rs,Df in branches(G,A) if not ok(info(Df,p))]
    return nondeg,A,bad
n=3; stats={}
for trial in range(6000):
    m=[[rnd.randrange(p) for w in range(n)] for v in range(n)]
    if not saturated(m,p): continue
    K=kernel(m,p)
    if not [t for t in K if sum(1 for x in t if x)>=2]: continue
    D=logquad(m,p)
    if not pclosed(D,p): continue
    for ch,rs,Df in branches(D,list(range(n))):
        s=info(Df,p)
        if ok(s): continue
        key=None
        if "nilpotent J" in s:
            L=[b.linear_coeffs() for b in Df]
            nz=[(i,j) for i in range(n) for j in range(n) if L[i][j]%p]
            if len(nz)==1:
                i,j=nz[0]  # D(u_i) = c u_j + ..., chain z1=u_i, z2=u_j
                flag = Df[j].xval(j)>=1 or Df[j].iszero()
                tiesok=all(ok(info(blow(Df,[i,j],i,{j:r},p)[0],p)) for r in range(1,p)) and ok(info(blow(Df,[i,j],j,{},p)[0],p))
                G,a=blow(Df,[i,j],i,{},p)
                islog=all(G[v].iszero() or G[v].xval(v)>=1 for v in range(n))
                if islog:
                    nondeg,A,bad=solve_log(G)
                    key=("chain",flag,tiesok,"nondeg" if nondeg else "DEG",len(bad))
                else: key=("chain",flag,tiesok,"notlog",info(G,p))
            else: key=("linear part not monomial",)
        else: key=(s,)
        stats[key]=stats.get(key,0)+1
for k,v in stats.items(): print(k,v)
