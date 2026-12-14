import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# linear changes of coordinates and chain coordinates for a rank one linear part

from poly import P
def matinv(M,p):
    n=len(M); A=[list(r)+[1 if i==j else 0 for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        piv=next(r for r in range(c,n) if A[r][c]%p); A[c],A[piv]=A[piv],A[c]
        iv=pow(A[c][c],p-2,p); A[c]=[(x*iv)%p for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]%p:
                f=A[r][c]; A[r]=[(x-f*y)%p for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def lin_change(D,M,p):
    # new coords y = M u ; returns D(y_i) as polys in y
    n=len(D); Mi=matinv(M,p); y=[P.var(p,n,i) for i in range(n)]
    imgs=[]
    for j in range(n):
        f=P(p,n)
        for k in range(n):
            if Mi[j][k]%p: f=f+y[k]*Mi[j][k]
        imgs.append(f)
    Du=[b.subs(imgs) for b in D]
    out=[]
    for i in range(n):
        f=P(p,n)
        for j in range(n):
            if M[i][j]%p: f=f+Du[j]*M[i][j]
        out.append(f)
    return out
def rank1_chain_coords(D,p):
    # D nilpotent with rank-1 linear part: returns (D in coords with D(y_i0)=y_k+..., others lin 0), i0, k
    n=len(D); L=[b.linear_coeffs() for b in D]
    i0=next(i for i in range(n) if any(L[i][j]%p for j in range(n)))
    c=[L[i][next(j for j in range(n) if L[i0][j]%p)]*pow(L[i0][next(j for j in range(n) if L[i0][j]%p)],p-2,p)%p for i in range(n)]
    ell=L[i0]
    k=next(j for j in range(n) if j!=i0 and ell[j]%p)
    M=[]
    for i in range(n):
        if i==i0: M.append([1 if j==i0 else 0 for j in range(n)])
        elif i==k: M.append([x%p for x in ell])
        else: M.append([(1 if j==i else 0)-(c[i] if j==i0 else 0) for j in range(n)])
    return lin_change(D,M,p),i0,k
