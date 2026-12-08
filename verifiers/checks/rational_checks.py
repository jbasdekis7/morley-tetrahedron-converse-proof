#!/usr/bin/env python3
"""Independent rational tests of the integer interval engine, with 160-bit outward reference arithmetic.

The widened secant engine is driven one primitive, one row and one six-edge system at a time, and every
returned interval must contain an independently computed reference: exact rationals for the primitives,
160-bit outward-rounded intervals for the radicals, derivative rows and secant rows. The row boxes include
boxes that straddle the discriminant boundary and boxes whose centre is not eligible.
"""
import ctypes as ct
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import floor, ceil, isqrt
from pathlib import Path
import random
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"secant"))
from replay import UNIT, LABELS, LP, LL, SIX, build, load

if not __debug__:
    raise RuntimeError("Run the checks with Python assertions enabled")

P=1<<160
SEED=8112609
def ceiling(n,d):
    return -((-n)//d)

@dataclass(frozen=True)
class I:
    lo:int
    hi:int

    @staticmethod
    def val(x):
        if isinstance(x,I):return x
        y=Q(x)*P
        return I(floor(y),ceil(y))

    def __add__(self,other):
        q=I.val(other)
        return I(self.lo+q.lo,self.hi+q.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,other):return self+-I.val(other)
    def __rsub__(self,other):return I.val(other)+-self
    def __mul__(self,other):
        q=I.val(other)
        corners=[a*b for a,b in product((self.lo,self.hi),(q.lo,q.hi))]
        return I(min(corners)//P,ceiling(max(corners),P))
    __rmul__=__mul__
    def __truediv__(self,other):
        q=I.val(other)
        if q.hi<0:return (-self)/(-q)
        assert q.lo>0
        a=self.lo*P
        b=self.hi*P
        return I(a//(q.lo if a<0 else q.hi),ceiling(b,q.hi if b<0 else q.lo))
    def __rtruediv__(self,other):return I.val(other)/self
    def sqrt(self):
        assert self.lo>=0
        return I(isqrt(self.lo*P),isqrt(self.hi*P-1)+1 if self.hi else 0)


def gram(a,b):
    return 4*sum(x*y for x,y in zip(a,b))-sum(a)*sum(b)


def model(values):
    # Derive the diagonal from the original quadratic b²-12U, independently
    # from the search's difference-of-edges expression for its discriminant.
    x=[I.val(Q(v,UNIT)) for v in values]
    A=[[I.val(0) for _ in range(4)] for _ in range(4)]
    for v,(a,b) in zip(x,LABELS):
        A[a][b]=A[b][a]=v
    hh=[]; ss=[]
    for a in range(4):
        row=[A[a][j] for j in range(4) if j!=a]
        T=sum(row);bb=1+2*T;U=4*sum(v*v for v in row)-T*T
        delta=bb*bb-12*U
        if delta.lo<=P:return None
        h=delta.sqrt();s=(bb-h)/6
        hh.append(h);ss.append(s);A[a][a]=s
    N=[gram(A[a],A[b]) for a,b in LABELS]
    F=[v*v*v+ss[a]*ss[b]*(2*n-3*v) for v,n,(a,b) in zip(x,N,LABELS)]
    return dict(x=x,A=A,h=hh,s=ss,N=N,F=F)


def independent_matrix(ex,ec):
    # Equal endpoints give the derivative. Distinct endpoints give a secant
    # via the exactly rationalized difference of square roots.
    X,C=ex["A"],ec["A"]
    V=[[(z+w)/2 for z,w in zip(rx,rc)] for rx,rc in zip(X,C)]
    ds=[[I.val(0)]*6 for _ in range(4)]
    for a in range(4):
        off=[V[a][b] for b in range(4) if a!=b]
        for k,edge in enumerate(LABELS):
            if a not in edge:continue
            b=sum(edge)-a
            # Δ is quadratic so its secant slope equals its gradient at the mean.
            T=sum(off);grad_delta=4-32*(3*V[a][b]-T)
            ds[a][k]=(2-grad_delta/(ex["h"][a]+ec["h"][a]))/6
    J=[]
    for e,(a,b) in enumerate(LABELS):
        line=[]
        xm,cm=ex["x"][e],ec["x"][e]
        px=X[a][a]*X[b][b];pc=C[a][a]*C[b][b]
        for k,(u,v) in enumerate(LABELS):
            # Directly differentiate/split the matrix product; each Gram
            # row difference stencil of the frozen implementation is bypassed.
            da=[I.val(0)]*4;db=[I.val(0)]*4
            da[a]=ds[a][k];db[b]=ds[b][k]
            if a==u:da[v]=I.val(1)
            if a==v:da[u]=I.val(1)
            if b==u:db[v]=I.val(1)
            if b==v:db[u]=I.val(1)
            dn=gram(da,V[b])+gram(V[a],db)
            dp=ds[a][k]*V[b][b]+V[a][a]*ds[b][k]
            val=dp*(ex["N"][e]+ec["N"][e]-3*(xm+cm)/2)+(px+pc)*dn
            if e==k:val=val+xm*xm+xm*cm+cm*cm-3*(px+pc)/2
            line.append(val)
        J.append(line)
    return J


def primitive_tests(lib,rng):
    lib.audit_op.argtypes=[ct.c_int,LL,LL,LL,LL,LP]
    out=(LL*2)()
    n=0
    def check(op,a,b,c,d,exact):
        nonlocal n
        lib.audit_op(op,a,b,c,d,out)
        assert tuple(out)==tuple(exact),(op,(a,b),(c,d),list(out),exact)
        n+=1
    values=[-2*UNIT-1,-UNIT,-1,0,1,UNIT-1,UNIT,UNIT+1,2*UNIT+1]
    intervals=[(a,b) for a,b in combinations(values,2)]+[(v,v) for v in values]
    for (a,b),(c,d) in product(intervals,repeat=2):
        nums=[w*z for w,z in product((a,b),(c,d))]
        check(0,a,b,c,d,(min(nums)//UNIT,ceiling(max(nums),UNIT)))
        check(6,a,b,c,d,(a+c,b+d))
        check(7,a,b,c,d,(a-d,b-c))
        if c>0 or d<0:
            quot=[Q(UNIT*w,z) for w,z in product((a,b),(c,d))]
            check(4,a,b,c,d,(floor(min(quot)),ceil(max(quot))))
        if c>0:
            nums=[w*z for w,z in product((a,b),(UNIT*UNIT//d,ceiling(UNIT*UNIT,c)))]
            check(3,a,b,c,d,(min(nums)//UNIT,ceiling(max(nums),UNIT)))
            assert out[0]<=min(quot) and max(quot)<=out[1]
            check(5,a,b,c,d,(a//c,ceiling(b,c)))
            check(8,a,b,c,d,(a*c,b*c))
    for a,b in intervals+[(1_700_000_000,2_147_483_647),(-2_147_483_647,-1_000_000_000)]:
        low=0 if a<=0<=b else min(a*a,b*b)
        check(1,a,b,0,0,(low//UNIT,ceiling(max(a*a,b*b),UNIT)))
        if a>=0:
            check(2,a,b,0,0,(isqrt(a*UNIT),isqrt(b*UNIT-1)+1 if b else 0))
    for _ in range(400):
        # Square-root brackets adjacent to integer squares.
        z=rng.randrange(2,2**22)
        a=max(0,(z*z)//UNIT+rng.choice((-1,0,1)))
        b=a+rng.choice((0,1,2))
        check(2,a,b,0,0,(isqrt(a*UNIT),isqrt(b*UNIT-1)+1 if b else 0))
    return n


def centered_row_tests(lib,rng):
    lib.audit_row.argtypes=[LP,LP,LP]
    trip=LL*3;buf=(LL*4)()
    tally=dict(boxes=0,eligible_points=0,cross_boundary=0,cross_with_ineligible_center=0,
               exact_delta_one=0,fully_enclosed=0)
    boxes=[]
    edge=[UNIT//4,UNIT//4,5*UNIT//8] # Δ=1 exactly.
    for d in (-2048,-4,-1,0,1,4,2048):
        for r in (0,1,32,8192):
            p=edge[:];p[2]+=d
            boxes.append(([a-r for a in p],[a+r for a in p]))
    for _ in range(200):
        p=[rng.randrange(UNIT//4,7*UNIT//8) for _ in range(3)]
        r=rng.choice((0,1,UNIT//1024,UNIT//16))
        boxes.append(([a-r for a in p],[a+r for a in p]))
    for lo,hi in boxes:
        ok=lib.audit_row(trip(*lo),trip(*hi),buf)
        center=tuple((a+b)//2 for a,b in zip(lo,hi))
        seen=set()
        cs=0
        for p in set([center,*product(*zip(lo,hi))]):
            x=[Q(v,UNIT) for v in p];T=sum(x)
            D=(1+2*T)**2-12*(4*sum(v*v for v in x)-T*T)
            side=(D>1)-(D<1)
            if p==center:cs=side
            seen.add(side)
            if D==1:tally["exact_delta_one"]+=1
            if D<=1:continue
            assert ok
            h=I.val(D).sqrt(); s=(I.val(1+2*T)-h)/6
            for k,ref in enumerate((s,h)):
                assert buf[2*k]*(P//UNIT)<=ref.lo<=ref.hi<=buf[2*k+1]*(P//UNIT)
                tally["fully_enclosed"]+=1
            tally["eligible_points"]+=1
        tally["boxes"]+=1
        if 1 in seen and min(seen)<=0:
            tally["cross_boundary"]+=1
            tally["cross_with_ineligible_center"]+=int(cs<=0)
    assert tally["cross_with_ineligible_center"] and tally["exact_delta_one"]
    return tally


def system_tests(orig,sec,rng):
    orig.audit_system.argtypes=[LP,LP,ct.c_int,LP]
    sec.audit_secant.argtypes=[LP,LP,LP,LP]
    secbuf=(LL*72)();derbuf=(LL*84)()
    stats=dict(full_containment=0,exact_boundary_overlap=0,derivative_points=0,secant_pairs=0,
               secant_difference_checks=0,degenerate_edge_probes=0,control_neighborhoods=0)
    def encl(ref,lo,hi):
        lo*=P//UNIT;hi*=P//UNIT
        assert ref.hi>=lo and ref.lo<=hi,(ref,lo,hi)
        if lo<=ref.lo<=ref.hi<=hi:stats["full_containment"]+=1
        else:
            assert ref.hi-ref.lo<1<<35
            stats["exact_boundary_overlap"]+=1
    centers=[]
    data=json.loads((HERE/"controls.json").read_bytes())["controls"]
    for rec in data.values():
        cc=list(map(Q,rec["center"]))
        centers.append(tuple(round(UNIT*cc[e]*cc[6+a]*cc[6+b]) for e,(a,b) in enumerate(LABELS)))
    cases=[]
    for lab,c in enumerate(centers):
        for r in (1,8,256,4096):
            for _ in range(3):
                x=tuple(z+rng.randrange(-r,r+1) for z in c)
                cases.append((c,x,r,"control_neighborhoods"))
    for c in ([UNIT//4,UNIT//2,UNIT//2,UNIT//2,UNIT//2,UNIT//4],
              [round(UNIT*(Q(2,3) if 3 in edge else Q(1,3))) for edge in LABELS],
              [round(UNIT*Q(2,3))]*6,[7*UNIT//16]*6):
        c=tuple(c)
        for r in (0,1,4,128):
            for sign in (-1,1):
                x=tuple(v+(sign*r if i%2 else -sign*r) for i,v in enumerate(c))
                cases.append((c,x,r,"degenerate_edge_probes"))
    for _ in range(140):
        c=tuple(rng.randrange(UNIT*5//16,UNIT*11//16) for i in range(6))
        r=rng.choice((0,16,UNIT//64,UNIT//16))
        x=tuple(z+rng.randrange(-r,r+1) for z in c)
        cases.append((c,x,r,None))
    for c,x,r,label in cases:
        mc=model(c);mx=model(x)
        if mc is None or mx is None:continue
        if label:stats[label]+=1
        a,b=SIX(*(i-r for i in c)),SIX(*(i+r for i in c))
        assert orig.audit_system(a,b,0,derbuf)
        deriv=independent_matrix(mx,mx)
        for k,val in enumerate(mx["F"]+sum(deriv,[])):encl(val,derbuf[2*k],derbuf[2*k+1])
        stats["derivative_points"]+=1
        physical_rows=all(mx["s"][i].lo>=3*P//16 and mx["s"][i].hi<=P//2 and
                      all(mx["s"][i].hi<=mx["A"][i][j].lo for j in range(4) if i!=j) for i in range(4))
        ok=sec.audit_secant(a,b,SIX(*c),secbuf)
        if physical_rows:assert ok
        if not (ok and physical_rows):continue
        ref=independent_matrix(mx,mc)
        for k,val in enumerate(sum(ref,[])):encl(val,secbuf[2*k],secbuf[2*k+1])
        for i in range(6):
            actual=mx["F"][i]-mc["F"][i]
            pred=sum(ref[i][k]*Q(x[k]-c[k],UNIT) for k in range(6))
            assert actual.lo<=pred.hi and pred.lo<=actual.hi
            assert max(pred.hi-pred.lo,actual.hi-actual.lo)<1<<35
            stats["secant_difference_checks"]+=1
        stats["secant_pairs"]+=1
    assert stats["secant_pairs"]>=60 and stats["derivative_points"]>=100
    return stats


def run():
    rng=random.Random(SEED);tic=time.monotonic()
    _,engine=load(build())
    primitive=primitive_tests(engine,rng)
    rows=centered_row_tests(engine,rng)
    systems=system_tests(engine,engine,rng)
    return dict(seed=SEED,precision_bits=160,primitive_checks=primitive,rows=rows,systems=systems,
                seconds=round(time.monotonic()-tic,1))


if __name__=="__main__":
    result=run()
    print(json.dumps(result,indent=1))
    if len(sys.argv)==3 and sys.argv[1]=="--json":
        Path(sys.argv[2]).write_text(json.dumps(result,indent=1)+chr(10),encoding="utf8")
    print("rational checks: PASS")
