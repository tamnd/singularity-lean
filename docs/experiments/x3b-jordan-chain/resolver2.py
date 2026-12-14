import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# resolver.py with a node budget

from resolver import *
class Budget(Exception): pass
def resolve2(D,p,depth,maxdepth,stats,budget,path=()):
    stats['nodes']=stats.get('nodes',0)+1
    if stats['nodes']>budget: raise Budget()
    s=info(D,p)
    if ok(s): return True
    if depth>=maxdepth:
        stats['fail']=stats.get('fail',0)+1
        if stats.get('failex') is None: stats['failex']=(path,s)
        return False
    D2,A,kind=choose_centre(D,p)
    stats[kind]=stats.get(kind,0)+1
    res=True
    for br,Df in branches(D2,A,p):
        res = resolve2(Df,p,depth+1,maxdepth,stats,budget,path+((kind,tuple(A),br),)) and res
    return res
