"""X3 experiment (G5.2-3), research note 30.

Random test of the gap delta = nu(D m) - nu(m) under point blowups, at p = 5: 400 random nilpotent fields with e = 1 and random arcs with values in Q + Q sqrt 2. It counts the transitions from a nilpotent ring to a singular ring and prints the cases where delta goes up. Note 30 Section 7.2.
"""
import os, sys, random; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, jordan_type
from blow import State
from hahn import S, gsub, gfloat, glt
from fractions import Fraction as Fr
def gmin(vs): return min(vs,key=gfloat)
p=5; n=4; rnd=random.Random(11)
z=[P.var(p,n,i) for i in range(n)]
inc=0; tot=0; examples=[]
for trial in range(400):
    # random nilpotent linear part: strictly upper triangular in a random order
    perm=list(range(n)); rnd.shuffle(perm)
    D=[P(p,n) for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            if rnd.random()<0.4: D[perm[a]]=D[perm[a]]+z[perm[b]]*rnd.randrange(1,p)
    if all(d.ord()>=2 for d in D): continue
    for j in range(n):
        for _ in range(2):
            i,k=rnd.randrange(n),rnd.randrange(n)
            D[j]=D[j]+z[i]*z[k]*rnd.randrange(0,p)
    # random arc: z_i = c t^{w_i} + small tail, w_i in Q+Q sqrt2
    ser=[]
    for i in range(n):
        a=Fr(rnd.randrange(1,12),rnd.randrange(1,5)); b=Fr(rnd.randrange(0,3),rnd.randrange(1,4))
        w=(a,b)
        terms={w:rnd.randrange(1,p),(a+Fr(1,3),b):rnd.randrange(1,p),(a+Fr(2,3),b+Fr(1,5)):rnd.randrange(1,p)}
        ser.append(S(p,terms,(a+6,b)))
    st=State(p,D,ser)
    for step in range(4):
        if st.e()!=1 or jordan_type(st.linear(),p) is None: break
        if any(v is None for v in st.nuvals()): break
        try:
            d0=gsub(gmin([v for v in st.nu_b() if v is not None]),gmin(st.nuvals()))
            Dold=[b.copy() for b in st.D]; sold=list(st.ser)
            st.blowup()
            if st.e()==0: break
            nb=[v for v in st.nu_b() if v is not None]
            if any(v is None for v in st.nuvals()) or not nb: break
            d1=gsub(gmin(nb),gmin(st.nuvals()))
        except Exception as ex: break
        tot+=1
        if glt(d0,d1):
            inc+=1
            if len(examples)<3: examples.append((Dold,[s.val() for s in sold],d0,d1))
print("transitions",tot,"increases",inc)
for E in examples: print(E)
