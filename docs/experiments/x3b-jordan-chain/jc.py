import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# coordinate blowups with a given chart and residues (blow), the classification smooth / multiplicative / nilpotent / e >= 2 (info), quadratic log fields (logquad)
"""Jordan chain experiments: symbolic coordinate blowups (chart and residues given), log fields."""

from poly import P, apply, jordan_type
from pclosed import pclosed

def V(p,n,i): return P.var(p,n,i)

def blow(D, S, chart, res, p):
    """blow up V(u_i: i in S) in chart u_chart, u_j = x (y_j + res[j]) for j in S minus chart.
    returns (newD, division_exponent)"""
    n=len(D); X=V(p,n,chart)
    imgs=[]
    for j in range(n):
        if j==chart: imgs.append(X)
        elif j in S: imgs.append(X*(V(p,n,j)+res.get(j,0)))
        else: imgs.append(V(p,n,j))
    Bs=[b.subs(imgs) for b in D]
    new=[]
    for j in range(n):
        if j==chart: new.append(X*Bs[chart])
        elif j in S: new.append(Bs[j]-(V(p,n,j)+res.get(j,0))*Bs[chart])
        else: new.append(X*Bs[j])
    sh=min(b.xval(chart) for b in new if not b.iszero())
    new=[b.divvar(chart,sh) for b in new]
    return new, sh-1

def info(D,p):
    e=min(b.ord() for b in D)
    if e==0: return "smooth"
    L=[b.linear_coeffs() for b in D]
    if e>=2: return f"e={e}"
    jt=jordan_type(L,p)
    if jt is None: return f"e=1 non-nilpotent (multiplicative if p-closed) L={L}"
    return f"e=1 nilpotent J={jt}"

def logquad(m,p):
    n=len(m)
    u=[V(p,n,i) for i in range(n)]
    D=[]
    for v in range(n):
        form=P(p,n)
        for w in range(n):
            if m[v][w]%p: form=form+u[w]*m[v][w]
        D.append(u[v]*form)
    return D
