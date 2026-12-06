import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# chain blowups of J_4 with zero residues

from jc import *
p=5; n=4
z=[V(p,n,i) for i in range(n)]; O=P(p,n)
J4=[z[1],z[2],z[3],O]
# chain blowups V(z3,z4) chart z3, V(z2,z3) chart z2, V(z1,z2) chart z1, zero residues
D=J4
for S,ch in [([2,3],2),([1,2],1),([0,1],0)]:
    D,a=blow(D,S,ch,{},p); print(S,ch,"a=",a,info(D,p)); print("  ",D)
print("pclosed",pclosed(D,p))
# test ties at each chain step
for S,ch,other in [([2,3],2,3)]:
    for r in range(1,p):
        D1,a=blow(J4,S,ch,{other:r},p); print("tie r=",r,info(D1,p))
