"""X3 experiment (G5.2-3), research note 30.

Exact computation of gamma(R, D) = sup over units u of ord c_{uD}. For w = u^(p-1), c_{uD} b_k = w D^p(z_k) - D^(p-1)(w) b_k is affine linear in the coefficients of w. So gamma >= N is the solvability of an affine linear system over GF(p) modulo m^(N+e), with w_0 = 1. The function gamma returns gamma exactly, or the string '>=Nmax' when the system is solvable for all N up to Nmax.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, apply_trunc
from itertools import combinations_with_replacement

def monos(n, d):
    out=[]
    def rec(i, left, cur):
        if i==n-1: out.append(tuple(cur+[left])); return
        for a in range(left,-1,-1): rec(i+1,left-a,cur+[a])
    rec(0,d,[]); return out

def solvable(rows, rhs, p):
    """rows: list of dict col->coef ; system sum rows*x = rhs mod p"""
    M=[(dict(r), v%p) for r,v in zip(rows,rhs)]
    piv={}
    basis=[]
    for r,v in M:
        r={c:x%p for c,x in r.items() if x%p}
        # reduce
        changed=True
        while r:
            c=min(r)
            if c in piv:
                pr,pv=piv[c]; f=r[c]
                for cc,x in pr.items():
                    r[cc]=(r.get(cc,0)-f*x)%p
                    if r[cc]==0: del r[cc]
                v=(v-f*pv)%p
            else:
                inv=pow(r[c],p-2,p)
                r={cc:(x*inv)%p for cc,x in r.items()}; v=(v*inv)%p
                piv[c]=(r,v); break
        else:
            if v: return False
    return True

def gamma(D, p, Nmax=8):
    n=len(D)
    ks=[k for k in range(n) if not D[k].iszero()]
    e=min(D[k].ord() for k in ks)
    if e==0: return 0
    k=min(ks,key=lambda k:D[k].ord())
    bk=D[k]; T=Nmax+e
    zk=P.var(p,n,k); Dp=zk
    for _ in range(p): Dp=apply_trunc(D,Dp,T+1)
    best=0
    for N in range(1,Nmax+1):
        T=N+e
        cols=[m for d in range(1,N) for m in monos(n,d)]
        # expression E(w) = w*Dp - D^{p-1}(w)*bk, truncated below degree T
        def expr(f):
            g=f
            for _ in range(p-1): g=apply_trunc(D,g,T)
            return ((f*Dp).trunc(T) - (g*bk).trunc(T)).trunc(T)
        one=P.const(p,n,1)
        E0=expr(one)
        colE=[expr(P(p,n,{m:1})) for m in cols]
        rowsidx=sorted(set(E0.t)|set().union(*[set(x.t) for x in colE]) if colE else set(E0.t))
        rows=[]; rhs=[]
        for mono in rowsidx:
            rows.append({j:colE[j].t.get(mono,0) for j in range(len(cols)) if colE[j].t.get(mono,0)})
            rhs.append(-E0.t.get(mono,0))
        if solvable(rows,rhs,p): best=N
        else: return best
    return (">=",best)
