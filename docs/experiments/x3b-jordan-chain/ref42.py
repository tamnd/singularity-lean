import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# referee check of Theorem 4.2 (b) of note 37 (handbook Theorem 5.3.16, part 2) against actual blowups (independent of t26/t28):
# type (4) flag adapted fields D(z_i) = sum_{k>=i} a_ik z_k with a_{i,i+1}=1, a_ii = c_i z1^K + extra terms
# vanishing on u2=u3=u4=0, random a_{i,k} (k>=i+2). Chain sequence, K-1 toric point blowups (chart z1),
# then all branches of the K-th point blowup. p-closedness is NOT imposed: "bad" = info is e>=2 or nilpotent.
import sys, random, itertools
from jc import *
p=int(sys.argv[1]); K=int(sys.argv[2]); trials=int(sys.argv[3]); random.seed(int(sys.argv[4]))
n=4; z=[V(p,n,i) for i in range(n)]
def zpow(K):
    x=z[0]
    for _ in range(K-1): x=x*z[0]
    return x
inv=lambda a: pow(a,p-2,p)
def pattern(c):
    c1,c2,c3,c4=c
    if c4%p: return None
    if K%p==(-1)%p and c2==0 and c3==0 and c1: return "i"
    if K%p==(-inv(2))%p and c3==0 and c1 and c2==(-c1*inv(2))%p: return "ii"
    if K%p==(-inv(3))%p and c1*c2*c3%p and c3==(-(1+K)*c1-c2)%p and (4*c1*c1+9*c1*c2+9*c2*c2)%p==0: return "iii"
    return None
def bad(s): return s.startswith("e=") and not s.startswith("e=1 non")
stats={}
cases=[]
# force some exceptional c vectors too
for c1 in range(1,p):
    cases.append((c1,(-c1*inv(2))%p,0,0)); cases.append((c1,0,0,0))
    for c2 in range(1,p):
        c3=(-(1+K)*c1-c2)%p; cases.append((c1,c2,c3,0))
for _ in range(trials): cases.append(tuple(random.randrange(p) for _ in range(4)))
mism=0
for c in cases:
    if not any(c): continue
    r=[random.randrange(p) for _ in range(6)]
    xk=zpow(K)
    a11=xk*c[0]+z[1]*r[0]; a22=xk*c[1]+z[2]*r[1]; a33=xk*c[2]+z[1]*z[0]*r[2]; a44=xk*c[3]+z[3]*r[3]
    D=[a11*z[0]+z[1]+z[2]*r[4], a22*z[1]+z[2]+z[3]*r[5], a33*z[2]+z[3], a44*z[3]]
    for S,ch in (([2,3],2),([1,2],1),([0,1],0)):
        D,a=blow(D,S,ch,{},p); assert a==0, ("chain a",a)
    ok=True
    for q in range(K-1):
        for rs in itertools.product(range(p),repeat=3):
            for ch in range(4):
                oth=[j for j in range(4) if j!=ch]
                if ch==0 and not any(rs): continue
                D2,a=blow(D,[0,1,2,3],ch,dict(zip(oth,rs)),p)
                if bad(info(D2,p)): ok=False
        D,a=blow(D,[0,1,2,3],0,{},p)
    badpts=set()
    for rs in itertools.product(range(p),repeat=3):
        for ch in range(4):
            oth=[j for j in range(4) if j!=ch]
            D2,a=blow(D,[0,1,2,3],ch,dict(zip(oth,rs)),p)
            if bad(info(D2,p)):
                tau=[0]*4; tau[ch]=1
                for j,v in zip(oth,rs): tau[j]=v
                f=[x for x in tau if x][0]; tau=tuple(x*inv(f)%p for x in tau)
                badpts.add(tau)
    pat=pattern(c); pred=tuple([1]+[(-x)%p for x in c[:3]])
    good = ok and (badpts==set() or (pat is not None and badpts=={pred}))
    key=(pat, len(badpts))
    stats[key]=stats.get(key,0)+1
    if not good:
        mism+=1; print("MISMATCH",c,r,ok,badpts,pat,flush=True)
print("p",p,"K",K,"cases",len(cases),"stats (pattern, #bad points):",stats,"mismatches",mism,flush=True)
