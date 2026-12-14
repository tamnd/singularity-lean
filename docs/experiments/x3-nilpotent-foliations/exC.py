"""X3 experiment (G5.2-3), research note 30.

The examples of note 30 Section 5 and Examples 3.5, 4.1, 4.2: the defect example of note 02 lifted to dimension 4 (E5a), J_4 on a defect arc with value group Z (E5b), the dicritical example D_6 with the centre V(z_1, z_2) from both sides (E6a, E6b), J_4 with the non-invariant curve centre V(z_1, z_2, z_3) (E7), and the cusp field at p = 5 and p = 7 along nuA2 (E8).
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run2 import *
p=5; z,O=Z(p)
J4=[z[1],z[2],z[3],O]
print("##### E5 note 02 defect example lifted to dim 4: D=d1, arc z1=t, z2=t+..., z3,z4 random")
run("E5a D=d1",p,[P.const(p,4,1),O,O,O],vals.arcZ(p,K=20,order=(1,1,2,2)),steps=0)
print("##### E5b nilpotent defect variant: J4 along a Gamma=Z arc with nu(z1)=1, nu(z2)=nu(z3)=nu(z4)=2")
run("E5b J4, arcZ",p,J4,vals.arcZ(p,K=30,order=(1,2,2,2)),steps=6)
print("##### E6 dicritical example D6 = z3(z1d1+z2d2)+z1d4, centre V(z1,z2)")
D6=[z[2]*z[0],z[2]*z[1],O,z[0]]
V=vals.nuA2(p,K=12)
run("E6a nu(z1)<nu(z2)",p,D6,V,steps=1,centres=[[0,1]])
V2=[V[1],V[0],V[2],V[3]]
run("E6b nu(z1)>nu(z2)",p,D6,V2,steps=1,centres=[[0,1]])
print("##### E7 J4 with non-invariant centre V(z1,z2,z3) (a curve)")
run("E7 J4 curve centre, nuA2",p,J4,vals.nuA2(p,K=12),steps=2,centres=[[0,1,2],None])
print("##### E8 cusp field in dim 4")
for pp in (5,7):
    z,O=Z(pp)
    run("E8 cusp 2z2d1+3z1^2d2, nuA2",pp,[2*z[1],3*z[0]**2,O,O],vals.nuA2(pp,K=12),steps=6)
