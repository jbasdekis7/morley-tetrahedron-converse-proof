#!/usr/bin/env python3
"""Rational probes of four screens of the secant engine: kernel-minor signs, the normal Gram test,
the opposite-reflection exit and the divided-row test.

Each probe builds exact rational data with a known answer (for example a matrix with a prescribed kernel
vector, or unit normals with an explicit positive kernel) and checks that the integer screen never rejects
an admissible configuration and never certifies a reflection whose exact determinant vanishes.
"""
import ctypes as ct
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
from math import floor, ceil, prod
from pathlib import Path
import random
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"secant"))
sys.path.insert(0,str(HERE.parent))
import toolchain
from replay import UNIT, LABELS, LP, LL, ENGINE

if not __debug__:
    raise RuntimeError("Run the checks with Python assertions enabled")

WRAPPER=r'''
#include "quotient_cover.c"
__declspec(dllexport) int test_predicates(int op,Int *p,Int *q_,Int *s_) {
    Box W[4][4],q[6],s[4];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int k=2*(4*i+j); W[i][j]=box(p[k],p[k+1]);
    }
    for(int i=0;i<6;i++)q[i]=box(q_[2*i],q_[2*i+1]);
    for(int i=0;i<4;i++)s[i]=box(s_[2*i],s_[2*i+1]);
    if(op==0)return same_sign_kernel(W);
    if(op==1)return excluded_normal_gram(q);
    if(op==2)return forces_reflection(q,s);
    return excludes_divided(W,q,s);
}
'''

def dim(A):
    n=len(A)
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*prod(A[i][j] for i,j in enumerate(p))
               for p in permutations(range(n)))

def omit(R,k):
    return [[v for j,v in enumerate(row) if j!=k] for row in R]

def known(row):
    return [(floor(Q(x)*UNIT),ceil(Q(x)*UNIT)) for x in row]

def library():
    folder=toolchain.BUILD/"secant-probes"
    folder.mkdir(parents=True,exist_ok=True)
    target=folder/"probes.c"
    if not target.is_file() or target.read_text(encoding="utf8")!=WRAPPER:
        target.write_text(WRAPPER,encoding="utf8",newline="\n")
    obj=ct.CDLL(str(toolchain.build(target,"secant-probes",traps=True,include=[ENGINE])))
    obj.test_predicates.argtypes=[ct.c_int,LP,LP,LP]
    def probe(op,ss=None,qq=None,W=None):
        def pack(z):
            return (LL*(2*len(z)))(*(v for pair in z for v in pair))
        return obj.test_predicates(op,pack(W or [(0,0)]*16),pack(qq or [(UNIT,UNIT)]*6),
                                   pack(ss or [(UNIT,UNIT)]*4))
    return probe

def invert_phi(v):
    # The real equation phi(x)=v is monotone on [1,2].
    lo,hi=UNIT,2*UNIT
    while hi-lo>1:
        m=(lo+hi)//2
        if (3*m*UNIT**2-m**3)*v.denominator>=2*v.numerator*UNIT**3:lo=m
        else:hi=m
    if (3*lo*UNIT**2-lo**3)*v.denominator==2*v.numerator*UNIT**3:return lo,lo
    if (3*hi*UNIT**2-hi**3)*v.denominator==2*v.numerator*UNIT**3:return hi,hi
    return lo,hi

def reflect(K,d,i,j):
    k,l=[s for s in range(4) if s not in (i,j)]
    m,h=(1+K[i][j])/2,(K[i][j]-1)/2
    a,x=(K[i][k]+K[j][k])/2,(K[i][k]-K[j][k])/2
    b,y=(K[i][l]+K[j][l])/2,(K[i][l]-K[j][l])/2
    t,w=(d[i]+d[j])/2,(d[i]-d[j])/2
    u,v=d[k],d[l];q=K[k][l]
    rows=[]
    for mean,U,V,mult in [(m*t,a*u,b*v,m),(a*t+x*w,u,q*v,a),(b*t+y*w,q*u,v,b)]:
        rows.append([2*h*(U+V-2*mean)-8*h*t*mult,u*(3*U-V-2*mean),v*(3*V-U-2*mean)])
    rows[1][1]-=8*h*t*t+(3-3*a*a-x*x)/2
    rows[2][2]-=8*h*t*t+(3-3*b*b-y*y)/2
    return dim(rows)

def run():
    start=time.monotonic()
    rng=random.Random(653772);old=new=library()
    counts=dict(kernel_matching_sign=0,kernel_mixed=0,kernel_degenerate=0,normal_admissible=0,
                normal_impossible=0,opposite_reflections_proved=0,
                reflection_exactly_singular=0,regular_divided_retained=0)
    # Prescribe a vector z and choose diagonal entries so Pz=1 exactly.
    for typ in ("positive","mixed","random","constant"):
        for _ in range(42):
            M=[[Q(0)]*4 for i in range(4)]
            for i,j in LABELS:
                M[i][j]=M[j][i]=Q(rng.randint(3,15),16)
            if typ in ("positive","mixed"):
                z=[rng.randrange(1,5) for i in range(4)]
                if typ=="mixed":z[rng.randrange(4)]*=-1
                for i in range(4):M[i][i]=(1-sum(v*t for v,t in zip(M[i],z)))/z[i]
            elif typ=="random":
                for i in range(4):M[i][i]=Q(rng.randrange(-8,8),16)
            else:M=[[Q(3,8)]*4 for i in range(4)]
            R=[[M[i][j]-M[3][j] for j in range(4)] for i in range(3)]
            cof=[(-1)**i*dim(omit(R,i)) for i in range(4)]
            assert all(sum(v*t for v,t in zip(r,cof))==0 for r in R)
            mixed=min(cof)<0<max(cof)
            val=old(0,W=known(sum(M,[])))
            if not val:assert mixed
            if all(v==0 for v in cof):
                assert val;counts["kernel_degenerate"]+=1
            elif mixed:
                assert not val;counts["kernel_mixed"]+=1
            else:
                assert val;counts["kernel_matching_sign"]+=1
    # Two mirror pairs give exact unit normals with an explicit strictly positive
    # kernel, including signed projected minors arbitrarily close to zero.
    for p in (Q(1,2**14),Q(1,64),Q(1,4),Q(2,3),Q(1023,1024)):
        for t in (Q(1,128),Q(1,3),Q(3,7),Q(65535,65536)):
            u,v=2*p/(1+p*p),(1-p*p)/(1+p*p)
            s,w=2*t/(1+t*t),(1-t*t)/(1+t*t)
            N=[(u,0,v),(-u,0,v),(0,s,-w),(0,-s,-w)]
            assert v>0 and w>0 and all(sum(k*r[j] for k,r in zip((w,w,v,v),N))==0 for j in range(3))
            assert all(sum(a*a for a in n)==1 for n in N)
            qq=[invert_phi(sum(a*b for a,b in zip(N[i],N[j]))) for i,j in LABELS]
            assert old(1,qq=qq)==0
            counts["normal_admissible"]+=1
    for q in (Q(1),Q(3,2),Q(2)):
        assert old(1,qq=known([q]*6))==1
        counts["normal_impossible"]+=1
    for zero in (False,True):
        for _ in range(48 if not zero else 5):
            ds=[Q(rng.randrange(55,84),128) if not zero else Q(0) for i in range(4)]
            K=[[Q(1) for _ in range(4)] for i in range(4)]
            for i,j in LABELS:K[i][j]=K[j][i]=Q(rng.randrange(129,256),128)
            q=known([K[i][j] for i,j in LABELS]);s=known([z*z for z in ds])
            dd=[reflect(K,ds,i,j) for i,j in LABELS]
            b=new(2,ss=s,qq=q)
            assert not b or any(dd[k] and dd[5-k] for k in range(3))
            if not any(dd):
                assert not b;counts["reflection_exactly_singular"]+=1
            counts["opposite_reflections_proved"]+=b
    assert counts["opposite_reflections_proved"]
    # Independent algebraic regular solution. q is the unique root of phi(q)=-1/3.
    # s=(q+2)/8; then 3s(q-1)^2=1 and all six mixed products equal -1/3.
    lo,hi=invert_phi(Q(-1,3)); q=tuple(Q(v,UNIT) for v in (lo,hi))
    st=[(z+2)/8 for z in q];xx=[a*b for a,b in zip(q,st)]
    sb=(floor(st[0]*UNIT),ceil(st[1]*UNIT));xb=(floor(xx[0]*UNIT),ceil(xx[1]*UNIT))
    W=[sb if i==j else xb for i in range(4) for j in range(4)]
    for test in (new,):
        assert test(0,W=W) and test(1,qq=[(lo,hi)]*6)==0
        assert test(2,ss=[sb]*4,qq=[(lo,hi)]*6)
        assert test(3,ss=[sb]*4,qq=[(lo,hi)]*6,W=W)==0
        counts["regular_divided_retained"]+=1
    return dict(seed=653772,tests=counts,regular_enclosures=dict(q=[lo,hi],s=sb,x=xb),
                seconds=round(time.monotonic()-start,1))



if __name__=="__main__":
    result=run()
    print(json.dumps(result,indent=1))
    if len(sys.argv)==3 and sys.argv[1]=="--json":
        Path(sys.argv[2]).write_text(json.dumps(result,indent=1)+chr(10),encoding="utf8")
    print("predicate probes: PASS")
