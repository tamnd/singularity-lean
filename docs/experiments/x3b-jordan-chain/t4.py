import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Theorem 5.3.12: chain sequences of the linear fields of types (4), (3,1), (2,2) and all branches of the blowup of V(u_A), p = 5

from jc import *
import itertools
p=5; n=4
z=[V(p,n,i) for i in range(n)]; O=P(p,n)
fields={
 "(4)":( [z[1],z[2],z[3],O], [([2,3],2,3),([1,2],1,2),([0,1],0,1)], [1,2,3]),
 "(3,1)":( [z[1],z[2],O,O], [([1,2],1,2),([0,1],0,1)], [1,2]),
 "(2,2)":( [z[1],O,z[3],O], [([0,1],0,1),([2,3],2,3)], [1,3]),
}
for name,(D0,chain,A) in fields.items():
    print("=== type",name,"pclosed",pclosed(D0,p))
    D=D0
    for S,ch,other in chain:
        # tie branch and the other chart
        for r in range(1,p):
            Dt,_=blow(D,S,ch,{other:r},p); assert info(Dt,p)=="smooth", (name,S,r,info(Dt,p))
        Do,_=blow(D,S,other,{},p); assert info(Do,p)=="smooth"
        D,a=blow(D,S,ch,{},p); print(" chain",S,"chart",ch,"a=",a,info(D,p))
    print(" log field:",D)
    # final blowup of V(u_A): all charts, all residue vectors
    bad=0; tot=0
    for ch in A:
        others=[j for j in A if j!=ch]
        for rs in itertools.product(range(p),repeat=len(others)):
            res={j:r for j,r in zip(others,rs)}
            Df,a=blow(D,A,ch,res,p); s=info(Df,p); tot+=1
            if not (s=="smooth" or "non-nilpotent" in s): bad+=1; print("  BAD",ch,res,s)
    print(" final centre V(u_A), A=",A,": branches",tot,"bad",bad)
