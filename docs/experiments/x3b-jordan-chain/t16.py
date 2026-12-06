import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields in dimension 3: classification of the bad branches (flag adapted, ties, log, nondegenerate)
exec(open(os.path.join(_HERE, 't14.py')).read().split("n=3; stats")[0])
from linch import rank1_chain_coords
from poly import rank_mod_p
def nilp_rank1(Df):
    D2,i,j=rank1_chain_coords(Df,p)
    flag = D2[j].iszero() or D2[j].xval(j)>=1
    tiesok=all(ok(info(blow(D2,[i,j],i,{j:r},p)[0],p)) for r in range(1,p)) and ok(info(blow(D2,[i,j],j,{},p)[0],p))
    G,a=blow(D2,[i,j],i,{},p)
    islog=all(G[v].iszero() or G[v].xval(v)>=1 for v in range(len(G)))
    if not islog: return ("chain",flag,tiesok,"notlog",info(G,p))
    nondeg,A,bad=solve_log(G)
    return ("chain",flag,tiesok,"nondeg" if nondeg else "DEG",len(bad))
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
        if "nilpotent J" in s:
            key=nilp_rank1(Df) if "(2, 1)" in s else (s,)
        else:
            islog=all(Df[v].iszero() or Df[v].xval(v)>=1 for v in range(n))
            key=("e2 log",)+tuple(solve_log(Df)[::2]) if islog else ("e2 notlog",)
            key=(key[0],key[1],len(key[2])) if islog else key
        stats[key]=stats.get(key,0)+1
for k,v in stats.items(): print(k,v)
