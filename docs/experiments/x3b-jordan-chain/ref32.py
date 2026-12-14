import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# referee check of Lemma 3.2 of note 37 (tie lemma, handbook Lemma 5.3.9) on random log fields G = sum u_v f_v d/du_v with F in (u_B):
# for every chart and residue vector of the blowup of V(u_B), compare the classification of the transform
# with the prediction "bad iff m tau = 0 and B(tau) nilpotent" (bad = e>=2 or nilpotent linear part).
import sys, random, itertools
from jc import *
from poly import matmul
p=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3]))
n=4; u=[V(p,n,i) for i in range(n)]
def nil(B):
    if not B: return True
    M=B
    for _ in range(len(B)-1): M=matmul(M,B,p)
    return all(x%p==0 for r in M for x in r)
def bad(s): return s.startswith("e=") and not s.startswith("e=1 non")
tot=0; badn=0; mism=0; impl_fail=0
for tr in range(trials):
    B=sorted(random.sample(range(n),random.choice([2,3,4])))
    # m with columns outside B zero; sometimes force a kernel vector to get degenerate cases
    m=[[random.randrange(p) if w in B else 0 for w in range(n)] for v in range(n)]
    if random.random()<0.6:
        tau0=[0]*n
        for w in B: tau0[w]=random.randrange(p)
        i0=random.choice(B); tau0[i0]=1
        # adjust column i0 so that m tau0 = 0
        for v in range(n):
            s=sum(m[v][w]*tau0[w] for w in B if w!=i0); m[v][i0]=(-s)%p
    D=[]
    for v in range(n):
        f=P(p,n)
        for w in B:
            if m[v][w]: f=f+u[w]*m[v][w]
        # random quadratic terms inside (u_B)
        for _ in range(2):
            w=random.choice(B); l=random.randrange(n); c=random.randrange(p)
            if c: f=f+u[w]*u[l]*c
        D.append(u[v]*f)
    for i0 in B:
        oth=[j for j in B if j!=i0]
        for rs in itertools.product(range(p),repeat=len(oth)):
            tau=[0]*n; tau[i0]=1
            for j,v in zip(oth,rs): tau[j]=v
            mt=[sum(m[v][w]*tau[w] for w in range(n))%p for v in range(n)]
            T=[j for j in oth if tau[j]]
            Bt=[[tau[j]*(m[j][k]-m[i0][k])%p for k in T] for j in T]
            pred=(not any(mt)) and nil(Bt)
            D2,a=blow(D,B,i0,dict(zip(oth,rs)),p)
            s=info(D2,p); b=bad(s); tot+=1; badn+=b
            if b and not pred: impl_fail+=1; print("IMPLICATION FAILS",m,B,i0,tau,s,flush=True)
            if b!=pred: mism+=1
print("p",p,"branches",tot,"bad",badn,"bad but not predicted",impl_fail,"predicted but not bad",mism-impl_fail,flush=True)
