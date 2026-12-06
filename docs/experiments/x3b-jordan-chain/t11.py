import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# degenerate log fields: blowup along the kernel line

from jc import *
import random, itertools
exec(open(os.path.join(_HERE, 't3.py')).read().split("rnd=random")[0])
p=5; rnd=random.Random(11)
def ok(s): return s=="smooth" or "non-nilpotent" in s
def change_line(D,t,p):
    n=len(D); k=next(i for i in range(n) if t[i]%p); inv=pow(t[k],p-2,p)
    c=[(t[j]*inv)%p for j in range(n)]
    y=[V(p,n,i) for i in range(n)]
    # u_k = y_k, u_j = y_j + c_j y_k
    imgs=[y[k] if j==k else y[j]+y[k]*c[j] for j in range(n)]
    Du=[b.subs(imgs) for b in D]
    new=[Du[k] if j==k else Du[j]-Du[k]*c[j] for j in range(n)]
    return new,[j for j in range(n) if j!=k]
def allbranches(D,A):
    bad=[]
    for ch in A:
        others=[j for j in A if j!=ch]
        for rs in itertools.product(range(p),repeat=len(others)):
            Df,a=blow(D,A,ch,dict(zip(others,rs)),p); s=info(Df,p)
            if not ok(s): bad.append((ch,rs,s,Df))
    return bad
n=3; cnt=0; stats={}
for trial in range(6000):
    m=[[rnd.randrange(p) for w in range(n)] for v in range(n)]
    if not saturated(m,p): continue
    K=kernel(m,p)
    if not [t for t in K if sum(1 for x in t if x)>=2]: continue
    D=logquad(m,p)
    if not pclosed(D,p): continue
    if not allbranches(D,list(range(n))): continue
    cnt+=1
    lines=set()
    for t in K:
        k=next(i for i in range(n) if t[i]); inv=pow(t[k],p-2,p); lines.add(tuple((x*inv)%p for x in t))
    dimK={1:1,4:1}.get(len(lines),len(lines))
    res=[]
    if len(lines)==1:
        t=list(lines)[0]; D2,A=change_line(D,t,p); b=allbranches(D2,A)
        res=("line",t,len(b),[x[:3] for x in b[:2]])
    else: res=("kernel dim>1, #lines",len(lines))
    print(m,res)
print("bad fields",cnt)
