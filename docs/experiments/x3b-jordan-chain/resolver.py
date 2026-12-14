import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# branch search: Jordan chain centre, V(u_A) for a log field, smallest coordinate centre in Sing, point; with a depth bound

from jc import *
from linch import lin_change
from poly import rank_mod_p
import itertools
def ok(s): return s=="smooth" or "non-nilpotent" in s
def vecmat(a,L,p): n=len(a); return [sum(a[i]*L[i][j] for i in range(n))%p for j in range(n)]
def jordan_basis(L,p):
    n=len(L); vecs=[]; chains=[]
    allv=[v for v in itertools.product(range(p),repeat=n) if any(v)]
    def chain(a):
        c=[list(a)]
        while True:
            b=vecmat(c[-1],L,p)
            if not any(b): return c
            c.append(b)
    while len(vecs)<n:
        best=None
        for a in allv:
            c=chain(a)
            if best is not None and len(c)<=len(best): continue
            if rank_mod_p(vecs+c,p)==len(vecs)+len(c): best=c
        chains.append(best); vecs+=best
    return chains
def branches(D,A,p):
    for ch in A:
        others=[j for j in A if j!=ch]
        for rs in itertools.product(range(p),repeat=len(others)):
            yield (ch,rs),blow(D,A,ch,dict(zip(others,rs)),p)[0]
def choose_centre(D,p):
    n=len(D); e=min(b.ord() for b in D)
    if e==1:
        L=[b.linear_coeffs() for b in D]
        ch=jordan_basis(L,p); ch.sort(key=len,reverse=True)
        M=[v for c in ch for v in c]
        D2=lin_change(D,M,p)
        r=len(ch[0]); assert r>=2
        return D2,[r-2,r-1],"chain"
    inv=[v for v in range(n) if D[v].iszero() or D[v].xval(v)>=1]
    if len(inv)==n:
        m=[D[v].divvar(v,1).linear_coeffs() for v in range(n)]
        A=[w for w in range(n) if any(m[v][w]%p for v in range(n))]
        if A: return D,A,"log"
    # largest coordinate subspace inside Sing(D): smallest A with every monomial of every coefficient in (u_A)
    for size in range(2,n):
        for A in itertools.combinations(range(n),size):
            if all(all(any(e[a] for a in A) for e in b.t) for b in D):
                return D,list(A),"singsub"
    return D,list(range(n)),"point"
def resolve(D,p,depth,maxdepth,stats,path=()):
    s=info(D,p)
    if ok(s): stats['ok']=stats.get('ok',0)+1; return True
    if depth>=maxdepth:
        stats['fail']=stats.get('fail',0)+1
        if stats.get('failex') is None: stats['failex']=(path,s,D)
        return False
    D2,A,kind=choose_centre(D,p)
    stats[kind]=stats.get(kind,0)+1
    res=True
    for br,Df in branches(D2,A,p):
        res = resolve(Df,p,depth+1,maxdepth,stats,path+((kind,tuple(A),br),)) and res
    return res
