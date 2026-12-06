import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields in dimension 3: examples of bad branches
exec(open(os.path.join(_HERE, 't14.py')).read().split("n=3; stats")[0])
n=3; shown={"e2":0,"nm":0}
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
        if s=="e=2" and shown["e2"]<3:
            shown["e2"]+=1; print("m",m,"K",K[:2],"branch",ch,rs,"D'",Df)
            islog=all(Df[v].iszero() or Df[v].xval(v)>=1 for v in range(n)); print("   islog",islog, solve_log(Df) if islog else "")
        if "nilpotent" in s and shown["nm"]<3:
            L=[b.linear_coeffs() for b in Df]
            if sum(1 for i in range(n) for j in range(n) if L[i][j]%p)>1:
                shown["nm"]+=1; print("m",m,"branch",ch,rs,"NM D'",Df)
