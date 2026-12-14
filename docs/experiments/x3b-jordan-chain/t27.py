import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# Example 5.3.19: the first point that is not flag adapted on a budget case, argument m
import ast

from resolver3 import *
from pclosed import pclosed
p=5
m=ast.literal_eval(sys.argv[1]); D=logquad(m,p)
def walk(D,depth,path):
    s=info(D,p)
    if ok(s) or depth>=5: return
    D2,A,kind=choose_centre3(D,p)
    if kind=="chain-noninv":
        print("first non-invariant chain point after",path,"\n  type",s,"\n  D (Jordan coords)",D2,"\n  pclosed",pclosed(D2,p)); raise SystemExit
    for br,Df in branches(D2,A,p): walk(Df,depth+1,path+[(kind,tuple(A),br)])
walk(D,0,[])
