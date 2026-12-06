import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields in dimension 4: classification of the bad branches, arguments N seed
exec(open(os.path.join(_HERE, 't16.py')).read().split("n=3; stats={}")[0])
import time
p=5; n=4; rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 5)
N=int(sys.argv[1]); found=0; stats={}; t0=time.time()
for trial in range(N):
    t=[rnd.randrange(p) for _ in range(n)]
    if sum(1 for x in t if x)<2: continue
    # rows orthogonal to t
    m=[]
    k=next(i for i in range(n) if t[i]); ik=pow(t[k],p-2,p)
    for v in range(n):
        r=[rnd.randrange(p) for _ in range(n)]
        s=sum(r[w]*t[w] for w in range(n) if w!=k)%p; r[k]=(-s*ik)%p; m.append(r)
    if not saturated(m,p): continue
    D=logquad(m,p)
    if not pclosed(D,p): continue
    found+=1
    for ch,rs,Df in branches(D,list(range(n))):
        s=info(Df,p)
        if ok(s): continue
        if "nilpotent J" in s:
            L=[b.linear_coeffs() for b in Df]
            key=nilp_rank1(Df) if rank_mod_p(L,p)==1 else (s,"rank>1")
        else:
            islog=all(Df[v].iszero() or Df[v].xval(v)>=1 for v in range(n))
            if islog:
                nd,A,bad=solve_log(Df); key=("e2 log",nd,len(bad))
            else: key=("e2 notlog",)
        stats[key]=stats.get(key,0)+1
print("found",found,"time",time.time()-t0)
for k,v in stats.items(): print(k,v)
