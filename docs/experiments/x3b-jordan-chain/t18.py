import os, sys; _HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [_HERE, os.path.join(_HERE, '..', 'x3-nilpotent-foliations')]
# the resolver on J_4, J_{3,1}, J_{2,2} and J_4 + z_1 E

from resolver import *
from pclosed import pclosed
p=5; n=4; z=[V(p,n,i) for i in range(n)]; O=P(p,n)
tests={"J4":[z[1],z[2],z[3],O],"J31":[z[1],z[2],O,O],"J22":[z[1],O,z[3],O],
 "J4+z1E":[z[1]+z[0]*z[0],z[2]+z[0]*z[1],z[3]+z[0]*z[2],z[0]*z[3]],
 "J4+z1E(1,1,1,0)":[z[1]+z[0]*z[0],z[2]+z[0]*z[1],z[3]+z[0]*z[2],O]}
for k,D in tests.items():
    st={}; r=resolve(D,p,0,6,st); print(k,pclosed(D,p),r,{a:b for a,b in st.items() if a!='failex'}, st.get('failex','')) 
