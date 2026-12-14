import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# type (4) chain log field after q toric u1-steps: m = [beta | E^q M_A], beta in column space (degenerate case);
# kernel vector tau=(1,t); check whether B(tau) can be nilpotent
import itertools, sys

from poly import matmul
def nilpotent(B,p):
    n=len(B)
    if n==0: return True
    M=B
    for _ in range(n-1): M=matmul(M,B,p)
    return all(x%p==0 for r in M for x in r)
for p in (5,7,11,13,17,19,23):
    bad=[]
    for q in range(p):
        MA=[[1,0,0],[(-1-q)%p,1,0],[(-q)%p,(-1)%p,1],[(-q)%p,0,(-1)%p]]
        for t in itertools.product(range(p),repeat=3):
            if not any(t): continue
            beta=[(-sum(MA[v][w]*t[w] for w in range(3)))%p for v in range(4)]
            m=[[beta[v]]+MA[v] for v in range(4)]
            tau=(1,)+t
            T=[j for j in (1,2,3) if tau[j]%p]
            B=[[tau[j]*(m[j][k]-m[0][k])%p for k in T] for j in T]
            if nilpotent(B,p): bad.append((q,t))
    reps=sorted({(q,t) for (q,t) in bad if [x for x in t if x][0]==1}); print("p",p,"bad:",len(bad),"reps (first nonzero t =1):",reps,flush=True)
