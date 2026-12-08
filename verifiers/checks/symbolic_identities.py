#!/usr/bin/env python3
"""Exact polynomial checks of the identities behind the argument (see docs/argument.md).

Each identity is expanded over the rationals and must vanish identically. Requires SymPy.
"""
from itertools import combinations
import json
from pathlib import Path
import sys
import time
import sympy as sp

if not __debug__:
    raise RuntimeError("Run the checks with Python assertions enabled")

groups={}
def verify(group,expr):
    assert sp.expand(expr)==0,(group,sp.expand(expr))
    groups[group]=groups.get(group,0)+1

def gram(a,b):
    return 4*sum(x*y for x,y in zip(a,b))-sum(a)*sum(b)

def phi(q):
    return (3*q-q**3)/2

def var(row):
    return sum((row[i]-row[j])**2 for i,j in combinations(range(3),2))

def disc(row):
    return 1+4*sum(row)-16*var(row)

def run():
    groups.clear()
    start=time.monotonic()
    xx=sp.symbols("x:3")
    cc=sp.symbols("c:3")
    s,t=sp.symbols("s t")
    T=sum(xx)
    U=4*sum(q*q for q in xx)-T*T
    verify("diagonal quadratic",gram([s,*xx],[s,*xx])-s-(3*s*s-(1+2*T)*s+U))
    verify("discriminant",(1+2*T)**2-12*U-disc(xx))
    verify("strict branch",(1+2*T)**2-12*U - (1+2*T-6*s)**2
           +12*(3*s*s-(1+2*T)*s+U))
    hh,hh0=sp.symbols("h h0")
    verify("rationalized sqrt",(hh**2-hh0**2)-2*hh0*(hh-hh0)-(hh-hh0)**2)
    dif=[x-c for x,c in zip(xx,cc)]
    tangent=sum(sp.diff(disc(cc),c)*u for c,u in zip(cc,dif))
    verify("exact centered Taylor",disc(xx)-disc(cc)-tangent+16*var(dif))
    rr=sp.symbols("rho")
    pt=[rr*x+(1-rr)*c for x,c in zip(xx,cc)]
    verify("discriminant concavity",disc(pt)-rr*disc(xx)-(1-rr)*disc(cc)
           -16*rr*(1-rr)*var(dif))
    r=[s,*xx];r0=[t,*cc];av=[(a+b)/2 for a,b in zip(r,r0)]
    h=1+2*sum(xx)-6*s;h0=1+2*sum(cc)-6*t
    verify("diagonal secant",(h+h0)*(s-t)/2-2*sum((4*av[i+1]-sum(av))*dif[i] for i in range(3))
           -(s-gram(r,r))+(t-gram(r0,r0)))
    for k in range(3):
        # Independently differentiate the two-radical forms after clearing denominators.
        verify("diagonal gradient", (4*h-sp.diff(disc(xx),xx[k]))-24*(4*xx[k]-T-s))
        verify("radical secant coefficients",
               2*(h+h0)-(4-32*(3*av[k+1]-sum(av[1:])))
               -24*(4*av[k+1]-sum(av)))
    a,b,c,d,n,m,p,q=sp.symbols("a b c d n m p q")
    verify("symmetric product",(a*b-c*d)-((b+d)*(a-c)+(a+c)*(b-d))/2)
    verify("residual secant",a**3+p*(2*n-3*a)-b**3-q*(2*m-3*b)
           -(a-b)*(a*a+a*b+b*b-3*(p+q)/2)
           -(p-q)*(n+m-3*(a+b)/2)-(p+q)*(n-m))
    u,v=sp.symbols("u v")
    ai=sp.symbols("A:4");bi=sp.symbols("B:4")
    aj=sp.symbols("C:4");bj=sp.symbols("D:4")
    for i in range(4):
        verify("Gram row derivative",sp.diff(gram(ai,aj),ai[i])-(4*aj[i]-sum(aj)))
    verify("bilinear secant",gram(ai,aj)-gram(bi,bj)-
           gram([a-b for a,b in zip(ai,bi)],[(a+b)/2 for a,b in zip(aj,bj)])-
           gram([(a+b)/2 for a,b in zip(ai,bi)],[a-b for a,b in zip(aj,bj)]))
    verify("distance",(a*b)*(a+b-3*c)+c**3-(b*(c-a)**2+a*(c-b)**2+c*(c-a)*(c-b)))
    verify("ellipse",2*(a+b)**2*(2-q)+2*(a-b)**2*(2+q)-8*(a*a+b*b-q*a*b))
    verify("ellipse diagonal bound",8*(a*a+b*b-q*a*b)-8*(b-q*a/2)**2-2*(4-q*q)*a*a)
    verify("scale moment 1",(q-1)*(2-q)*(q+3)+q**3-7*q+6)
    verify("scale moment 2",(q-1)*(2-q)*(3*q+5)-(4*q*q-10-3*(q**3-3*q)))
    verify("scale moments",(a*a+a*b+b*b)-3*(a*a+b*b)/2+(a-b)**2/2)
    verify("scale variance",4*(v-u)**2-gram(ai,ai)-4*sum((z-u)*(v-z) for z in ai)
           -(sum(ai)-2*(u+v))**2)
    verify("normal map",2*(1-phi(q))-(q-1)**2*(q+2))
    verify("normal map",2*(1+phi(q))-(2-q)*(q+1)**2)
    verify("normal map",phi(p)-phi(q)-(p-q)*(3-p*p-p*q-q*q)/2)
    assert phi(sp.Rational(11,6))==-sp.Rational(143,432)>-sp.Rational(1,3)
    triples=sp.Matrix(3,4,sp.symbols("M:12"))
    signed=sp.Matrix([(-1)**k*triples[:,[i for i in range(4) if i!=k]].det() for k in range(4)])
    for eq in triples*signed:verify("kernel cofactor orientation",eq)
    aa,bb,cc,dd,ee,ff=sp.symbols("aa bb cc dd ee ff")
    gram_mat=sp.Matrix([[1,aa,bb,cc],[aa,1,dd,ee],[bb,dd,1,ff],[cc,ee,ff,1]])
    den=1-aa*aa;uu=dd-aa*bb;vv=ee-aa*cc
    mm=den*(1-bb*bb)-uu*uu;nn=den*(1-cc*cc)-vv*vv;zz=den*(ff-bb*cc)-uu*vv
    verify("normal Schur complements",mm-gram_mat[:3,:3].det())
    verify("normal Schur complements",nn-gram_mat.extract([0,1,3],[0,1,3]).det())
    verify("normal Schur complements",mm*nn-zz*zz-den*gram_mat.det())
    # K, d have no prescribed relations here. Compute the arbitrary residual
    # differences and compare to the matrix implemented by the six-edge engine.
    K=gram_mat;d=sp.symbols("d:4")
    rows=[[K[i,j]*d[j] for j in range(4)] for i in range(4)]
    res=lambda i,j: gram(rows[i],rows[j])-phi(K[i,j])
    for i,j in combinations(range(4),2):
        k,l=[z for z in range(4) if z not in (i,j)]
        m,h=(1+K[i,j])/2,(K[i,j]-1)/2
        t,w=(d[i]+d[j])/2,(d[i]-d[j])/2
        a,x=(K[i,k]+K[j,k])/2,(K[i,k]-K[j,k])/2
        b,y=(K[i,l]+K[j,l])/2,(K[i,l]-K[j,l])/2
        uv,vw=d[k],d[l];edge=K[k,l]
        mat=sp.zeros(3,3)
        for z,(s,A,B,M) in enumerate(((m*t,a*uv,b*vw,m),(a*t+x*w,uv,edge*vw,a),
                                       (b*t+y*w,edge*uv,vw,b))):
            mat[z,0]=2*h*(A+B-2*s)-8*h*t*M
            mat[z,1]=uv*(3*A-B-2*s)
            mat[z,2]=vw*(3*B-A-2*s)
        mat[1,1]-=8*h*t*t+(3-3*a*a-x*x)/2
        mat[2,2]-=8*h*t*t+(3-3*b*b-y*y)/2
        rhs=sp.Matrix([(res(i,i)-res(j,j))/4,(res(i,k)-res(j,k))/2,(res(i,l)-res(j,l))/2])
        for residual in mat*sp.Matrix([w,x,y])-rhs:verify("reflection on all six edges",residual)
        e=K[i,j]-1
        delta=[z-r for z,r in zip(rows[i],rows[j])]
        verify("divided norm",gram(delta,delta)-e*e*(K[i,j]+2)-res(i,i)-res(j,j)+2*res(i,j))
        for r in range(4):
            Z=[4*K[r,c]*d[r]*d[c]-sum(K[r,h]*d[r]*d[h] for h in range(4)) for c in range(4)]
            expected=(d[i]*e*e*(K[i,j]+2)/2 if r==i else
                      -d[j]*e*e*(K[i,j]+2)/2 if r==j else
                      d[r]*(3-K[r,i]**2-K[r,i]*K[r,j]-K[r,j]**2)*(K[r,i]-K[r,j])/2)
            verify("divided rows",sum(z*c for z,c in zip(Z,delta))-expected-d[r]*(res(r,i)-res(r,j)))
    # Exceptional P3P projections and the base determinant identity.
    r,beta,gamma,alpha=sp.symbols("r beta gamma alpha")
    N=1-r*r; D=2*(beta-gamma*r)
    poly=sp.Poly((1-2*alpha*r)*D**2+2*gamma*r*N*D-N*N,r)
    verify("quartic degree",poly.nth(0)-(4*beta**2-1))
    verify("quartic degree",poly.nth(4)-(4*gamma**2-1))
    u,v,w=sp.symbols("u v w")
    base=sp.Matrix([[1,u+1,v+1],[u+1,1,w+1],[v+1,w+1,1]])
    verify("base determinant",base.det()-(4*u*v-(u+v-w)**2+2*u*v*w))
    val=1+2*alpha*beta*gamma-alpha**2-beta**2-gamma**2
    for z in (-sp.Rational(1,2),sp.Rational(1,2)):
        for sig in (-1,1):
            assert val.subs({beta:z,gamma:sig*z,alpha:-sp.Rational(sig,2)})==0
    distance_syzygy()
    return dict(identities=dict(groups),total=sum(groups.values()),sympy=sp.__version__,
                seconds=round(time.monotonic()-start,1))


def distance_syzygy():
    """The polynomial behind the common-scale distance leaves (docs/hybrid_certificate.md).

    For every pair i<j, with P a symmetric 4 x 4 matrix of ten free entries, N=PGP and G=4I-J:
    R = ab(D_i+D_j) - F_ij, where D_i=N_ii-P_ii and F_ij=x^3+ab(2N_ij-3x)."""
    names={}
    def entry(i,j):
        key=(min(i,j),max(i,j))
        if key not in names:names[key]=sp.Symbol("P%d%d"%key)
        return names[key]
    rows=[[entry(i,j) for j in range(4)] for i in range(4)]
    for i,j in combinations(range(4),2):
        k,l=[z for z in range(4) if z not in (i,j)]
        a,b,x=rows[i][i],rows[j][j],rows[i][j]
        u,v=rows[i][k]-rows[j][k],rows[i][l]-rows[j][l]
        R=a*b*(3*a*a+3*b*b+2*a*b-8*x*(a+b)+8*x*x+3*u*u+3*v*v-2*u*v-2*(a-b)*(u+v)-a-b+3*x)-x**3
        Di=gram(rows[i],rows[i])-a;Dj=gram(rows[j],rows[j])-b
        F=x**3+a*b*(2*gram(rows[i],rows[j])-3*x)
        verify("distance syzygy on all six pairs",R-(a*b*(Di+Dj)-F))


if __name__=="__main__":
    result=run()
    print(json.dumps(result,indent=1))
    if len(sys.argv)==3 and sys.argv[1]=="--json":
        Path(sys.argv[2]).write_text(json.dumps(result,indent=1)+chr(10),encoding="utf8")
    print("symbolic identities: PASS (%d)"%result["total"])
