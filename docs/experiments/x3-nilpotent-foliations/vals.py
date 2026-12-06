"""X3 experiment (G5.2-3), research note 30.

The arcs (generalized power series) that define the test valuations of note 30 Section 6.2: nuA2, nuB, nuB2, nuC2, nuP, the older nuA, nuC, nuG, and the arcs arcZ with value group Z and random coefficients. Only finitely many terms of each arc are used (see the README for the precision rule).
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hahn import S, ZERO
from fractions import Fraction as Fr
INF=(Fr(10**6),Fr(0))
def q(a,b=0): return (Fr(a),Fr(b))

def nuA(p,K=4, coeffs=(1,2,3,1,4,2,3,1)):
    """N(1,3): z1=t, z_j = sum_n c t^{j - p^-n}; Gamma = Z[1/p]"""
    z1=S(p,{q(1):1},INF)
    out=[z1]
    for j,shift in [(2,0),(3,1),(4,2)]:
        terms={}
        for nn in range(1,K+1):
            terms[q(Fr(j)-Fr(1,p**nn))]=coeffs[(nn+shift)%len(coeffs)]
        out.append(S(p,terms,q(Fr(j)-Fr(1,p**(K+1)))))
    return out

def nuB(p,K=5):
    """Z(2,2) candidate: z1=t, z2=t^sqrt2, z3=sum t^{2-(sqrt2-1)^n}, z4=sum t^{3-(sqrt2-1)^n} (n>=1)"""
    z1=S(p,{q(1):1},INF); z2=S(p,{q(0,1):1},INF)
    def powu(nn):  # (sqrt2-1)^n as (a,b)
        a,b=Fr(1),Fr(0)
        for _ in range(nn): a,b = -a+2*b, a-b
        return (a,b)
    out=[z1,z2]
    for base,cs in [(2,(1,2,3,4,1,2,3)),(3,(2,1,1,3,4,2,1))]:
        terms={}
        for nn in range(1,K+1):
            a,b=powu(nn); terms[(Fr(base)-a,-b)]=cs[nn%len(cs)]
        a,b=powu(K+1)
        out.append(S(p,terms,(Fr(base)-a,-b)))
    return out

def nuC(p,K=4):
    """N(2,2) candidate: z1=t, z2=t^sqrt2, z3=sum t^{2-p^-n}, z4 = sum t^{(1+sqrt2) - p^-n sqrt2}"""
    z1=S(p,{q(1):1},INF); z2=S(p,{q(0,1):1},INF)
    t3={q(Fr(2)-Fr(1,p**nn)):(nn%3)+1 for nn in range(1,K+1)}
    t4={(Fr(1),Fr(1)-Fr(1,p**nn)):((nn+1)%4)+1 for nn in range(1,K+1)}
    return [z1,z2,S(p,t3,q(Fr(2)-Fr(1,p**(K+1)))),S(p,t4,(Fr(1),Fr(1)-Fr(1,p**(K+1))))]

def nuG(p,K=6):
    """generic direction: z_j = a_j t + (higher, p-adic accumulating) with a=(1,2,3,4)"""
    out=[]
    for j,a in enumerate([1,2,3,4]):
        terms={q(1):a}
        for nn in range(1,K+1): terms[q(Fr(2)-Fr(1,p**nn))]=(j+nn)%p or 1
        out.append(S(p,terms,q(Fr(2)-Fr(1,p**(K+1)))))
    return out

def nuA2(p,K=10,cs=((1,2,3,4,1,3,2,4,1,2,3,4),(2,1,4,3,3,1,4,2,2,1,4,3),(3,4,1,2,4,2,1,3,3,4,1,2))):
    """N(1,3), well separated: z1=t, z_j = sum_{n=1..K} c t^{(j-1)+n-p^-n}; Gamma=Z[1/p]"""
    out=[S(p,{q(1):1},INF)]
    for j in (2,3,4):
        terms={q(Fr(j-1+nn)-Fr(1,p**nn)):cs[j-2][nn%len(cs[j-2])] for nn in range(1,K+1)}
        out.append(S(p,terms,q(Fr(j-1+K+1)-Fr(1,p**(K+1)))))
    return out

def nuB2(p,K=10):
    """Z(2,2), well separated: z1=t, z2=t^sqrt2, z3=sum c t^{1+n sqrt2}, z4=sum c t^{n+sqrt2}, n=1..K (Gamma=Z+Z sqrt2)"""
    out=[S(p,{q(1):1},INF),S(p,{q(0,1):1},INF)]
    t3={q(1,nn):(nn%(p-1))+1 for nn in range(1,K+1)}
    t4={q(nn+1,1):((2*nn)%(p-1))+1 for nn in range(1,K+1)}
    out.append(S(p,t3,q(1,K+1))); out.append(S(p,t4,q(K+2,1)))
    return out

def nuC2(p,K=10):
    """N(2,2), well separated: z1=t, z2=t^sqrt2, z3=sum c t^{n+1-p^-n}, z4=sum c t^{n+sqrt2-p^-n}; Gamma=Z[1/p]+Z sqrt2"""
    out=[S(p,{q(1):1},INF),S(p,{q(0,1):1},INF)]
    t3={q(Fr(nn+1)-Fr(1,p**nn)):(nn%(p-1))+1 for nn in range(1,K+1)}
    t4={(Fr(nn)-Fr(1,p**nn),Fr(1)):((nn+1)%(p-1))+1 for nn in range(1,K+1)}
    out.append(S(p,t3,q(Fr(K+2)-Fr(1,p**(K+1))))); out.append(S(p,t4,(Fr(K+1)-Fr(1,p**(K+1)),Fr(1))))
    return out

def arcZ(p,K=30,lead=(1,0,0,0),order=(1,2,2,2),seed=7):
    """Gamma=Z arc z_j = sum_{n>=order_j} c t^n with pseudo-random coefficients (models a transcendental arc)."""
    import random; rnd=random.Random(seed)
    out=[]
    for j in range(4):
        terms={q(nn):(rnd.randrange(1,p)) for nn in range(order[j],K+1)}
        if j==0: terms={q(1):1}
        out.append(S(p,terms,q(K+1) if j else INF))
    return out

def nuP(p,K=8,c3=2,c4=3):
    """Proposition C test, N(2,2): z1=t, z2=t^sqrt2, z3=t^{1+sqrt2}(c3+sum t^{1-p^-n}), z4=t^{2+sqrt2}(c4+sum t^{1-p^-n})"""
    out=[S(p,{q(1):1},INF),S(p,{q(0,1):1},INF)]
    for base,c0 in (((Fr(1),Fr(1)),c3),((Fr(2),Fr(1)),c4)):
        terms={base:c0}
        for nn in range(1,K+1): terms[(base[0]+1-Fr(1,p**nn),base[1])]=(nn%(p-1))+1
        out.append(S(p,terms,(base[0]+1-Fr(1,p**(K+1)),base[1])))
    return out
