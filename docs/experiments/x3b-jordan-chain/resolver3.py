import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# resolver2.py plus invariant codimension 2 coordinate centres when the chain centre is not invariant

from resolver import *
from linch import lin_change
import itertools
def in_ideal_coord(b,B): return all(any(e[x] for x in B) for e in b.t)
def lin_changes(n,p):
    I=[[1 if i==j else 0 for j in range(n)] for i in range(n)]
    yield I
    for i in range(n):
        for j in range(n):
            if i==j: continue
            for c in range(1,p):
                M=[r[:] for r in I]; M[i][j]=c; yield M
def choose_centre3(D,p):
    n=len(D); e=min(b.ord() for b in D)
    if e==1:
        L=[b.linear_coeffs() for b in D]
        ch=jordan_basis(L,p); ch.sort(key=len,reverse=True)
        M0=[v for c in ch for v in c]
        D0=lin_change(D,M0,p)
        r=len(ch[0])
        A=[r-2,r-1]
        if all(in_ideal_coord(D0[i],A) for i in A): return D0,A,"chain"
        # search invariant codim-2 coordinate centres (after small linear changes of Jordan coords) with L_N nonzero
        cands=[]
        for M in lin_changes(n,p):
            D2=lin_change(D0,M,p)
            L2=[b.linear_coeffs() for b in D2]
            for a,b in itertools.permutations(range(n),2):
                if L2[a][b]%p==0: continue
                if not (in_ideal_coord(D2[a],[a,b]) and in_ideal_coord(D2[b],[a,b])): continue
                insing=all(in_ideal_coord(D2[v],[a,b]) for v in range(n))
                cands.append((0 if insing else 1,D2,[a,b]))
                if insing: return D2,[a,b],"invsing"
        if cands: return cands[0][1],cands[0][2],"inv"
        return D0,A,"chain-noninv"
    return choose_centre(D,p)
class Budget(Exception): pass
def resolve3(D,p,depth,maxdepth,stats,budget,path=()):
    stats['nodes']=stats.get('nodes',0)+1
    if stats['nodes']>budget: raise Budget()
    s=info(D,p)
    if ok(s): return True
    if depth>=maxdepth:
        stats['fail']=stats.get('fail',0)+1
        if stats.get('failex') is None: stats['failex']=(path,s)
        return False
    D2,A,kind=choose_centre3(D,p)
    stats[kind]=stats.get(kind,0)+1
    res=True
    for br,Df in branches(D2,A,p):
        res = resolve3(Df,p,depth+1,maxdepth,stats,budget,path+((kind,tuple(A),br),)) and res
    return res
