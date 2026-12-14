import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# check the closed form classification of nilpotent ties for type (4), alpha=0 (K = q+1):
# B = diag(t) C_K, C_K = [[-1-K,1,0],[-K,-1,1],[-K,0,-1]]; predicted bad t (t != 0):
# (i) K=-1, t=(a,0,0); (ii) K=-1/2, t=(a,-a/2,0); (iii) K=-1/3, t2 t3 t4 != 0, t4=-(1+K)t2-t3, 4t2^2+9t2t3+9t3^2=0
import itertools, sys

from poly import matmul
def nil(B,p):
    n=len(B)
    if n==0: return True
    M=B
    for _ in range(n-1): M=matmul(M,B,p)
    return all(x%p==0 for r in M for x in r)
def pred(K,t,p):
    t2,t3,t4=t; inv=lambda a: pow(a,p-2,p)
    if K%p==(-1)%p and t3==0 and t4==0 and t2: return True
    if K%p==(-inv(2))%p and t4==0 and t2 and t3==(-t2*inv(2))%p: return True
    if K%p==(-inv(3))%p and t2 and t3 and t4 and t4==(-(1+K)*t2-t3)%p and (4*t2*t2+9*t2*t3+9*t3*t3)%p==0: return True
    return False
for p in (5,7,11,13,17,19,23,29,31):
    mism=0; nb=0
    for K in range(p):
        C=[[(-1-K)%p,1,0],[(-K)%p,p-1,1],[(-K)%p,0,p-1]]
        for t in itertools.product(range(p),repeat=3):
            if not any(t): continue
            T=[j for j in range(3) if t[j]]
            B=[[t[j]*C[j][k]%p for k in T] for j in T]
            b=nil(B,p); nb+=b
            if b!=pred(K,t,p): mism+=1
    print("p",p,"nilpotent ties",nb,"mismatches with closed form",mism,flush=True)
