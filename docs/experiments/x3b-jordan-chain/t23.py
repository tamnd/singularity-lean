import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# tracing helper for budget cases, arguments m depth
import ast

from resolver2 import *
p=5
m=ast.literal_eval(sys.argv[1])
D=logquad(m,p)
def walk(D,depth,path):
    s=info(D,p)
    if ok(s): return
    if depth>=int(sys.argv[2]):
        print("FAILPATH"); 
        for x in path: print("   ",x)
        print("   final",s,D); raise SystemExit
    D2,A,kind=choose_centre(D,p)
    for br,Df in branches(D2,A,p):
        walk(Df,depth+1,path+[(kind,A,br,info(Df,p),str(Df) if not ok(info(Df,p)) else "")])
walk(D,0,[])
