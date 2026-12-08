"""Arbitrary-precision integer evaluation of the row and tensor distance claims."""
from functools import cache,lru_cache
from itertools import product
from math import comb,isqrt
from common import *
from witness import coverage
import extrema

def minus(p,q):return p[0]-q[1],p[1]-q[0]

def cut(p,q):return max(p[0],q[0]),min(p[1],q[1])

def subcell(p,i,n):return tuple(p[0]+(p[1]-p[0])*k//n for k in (i,i+1))

def ceil(a,b):return -((-a)//b)

def rounded(p):return p[0]//16,ceil(p[1],16)

@lru_cache(maxsize=240000)
def row_range(row):
    return extrema.bounds(row)

@lru_cache(maxsize=240000)
def possible(s,xx):
    h=min(s[1],*(p[1] for p in xx))
    if h<s[0]:return False
    minimum,d,_=extrema.extrema(h,xx)
    return minimum<=h*U*d and extrema.extrema(s[0],xx)[2]>=s[0]*U

@lru_cache(maxsize=150000)
def trim(s,row,k,probes):
    old=row[k];l,h=old
    for _ in range(probes):
        if h-l<=1:break
        t=(l+h)//2
        if possible(s,row[:k]+((old[0],t),)+row[k+1:]):h=t
        else:l=t
    lower=l;h=old[1]
    for _ in range(probes):
        if h-l<=1:break
        t=(l+h)//2
        if possible(s,row[:k]+((t,old[1]),)+row[k+1:]):l=t
        else:h=t
    return row[:k]+((lower,h),)+row[k+1:]

@lru_cache(maxsize=50000)
def init(src,advance):
    lo=[ends(a)[0] for a in src];hi=[ends(a)[1] for a in src]
    o=order(tuple(map(root,src)));s=[(3*U//16,U//2)]*4
    for it in range(advance+1):
        for i in range(6):
            for j in range(i+1,6):
                if o[i]>>j&1:
                    lo[i]=max(lo[i],lo[j]);hi[j]=min(hi[i],hi[j])
                    if lo[i]>hi[i] or lo[j]>hi[j]:return None
        for i,ix in enumerate(INC):
            bound=row_range(tuple(sorted((lo[e],hi[e]) for e in ix)))
            if bound is None:return None
            s[i]=cut(s[i],bound)
            if s[i][0]>s[i][1]:return None
        L=max(a for a,b in s);H=min(b for a,b in s)
        if 3*L>=4*H:return None
        s=[cut(p,(3*L//4,ceil(4*H,3))) for p in s]
        if any(a>b for a,b in s) or 24*sum(b for a,b in s)<=23*U:return None
        if it==advance:return tuple(zip(lo,hi)),tuple(s)
        for i,ix in enumerate(INC):
            row=tuple((lo[e],hi[e]) for e in ix)
            if not possible(s[i],row):return None
            for j,e in enumerate(ix):
                row=trim(s[i],row,j,4);lo[e],hi[e]=row[j]
    raise ArithmeticError

@lru_cache(maxsize=140000)
def row_atom(edges,s,i,h,m,q):
    b=subcell(s[i],h,m);row=tuple(edges[e] for e in INC[i])
    if q:
        if not possible(b,row):return b,None
        for k in range(3):row=trim(b,row,k,q)
    z=[None]*4
    for t,e in zip(row,INC[i]):z[sum(EDGES[e])-i]=t
    return b,tuple(z)

@lru_cache(maxsize=18000)
def controls(p,n):
    # Monomial degree k, elevated to degree n. Every entry scaled by n.
    l,h=p
    return tuple(tuple(sum(comb(j,a)*comb(n-j,k-a)*l**(k-a)*h**a
                           for a in range(max(0,k+j-n),min(k,j)+1))*n//comb(n,k)
                       for k in range(n+1)) for j in range(n+1))

@lru_cache(maxsize=40000)
def uvterms(u,v):
    # Coefficients of 4*(3u^2+3v^2-2uv), 4*2*(u+v).
    return tuple((6*(a2+b2)-2*a1*b1,4*(a1+b1)) for _,a1,a2 in controls(u,2)
                 for _,b1,b2 in controls(v,2))

@lru_cache(maxsize=85000)
def tensor(a,b,x,u,v):
    D=65536
    ca,cb,cx=(controls(rounded(p),3) for p in (a,b,x))
    uv=uvterms(rounded(u),rounded(v));sgn=0
    for _,a1,a2,a3 in ca:
        for _,b1,b2,b3 in cb:
            g=a1*b1;S=a2*b1+a1*b2;Z=a2*b1-a1*b2
            c=3*(3*(a3*b1+a1*b3)+2*a2*b2-D*S)
            p=[(3*D*g-8*S)*x1+8*g*x2-9*D*x3 for _,x1,x2,x3 in cx]
            h=[3*g*h1-3*Z*h2 for h1,h2 in uv]
            low=4*(c+min(p))+min(h);high=4*(c+max(p))+max(h)
            val=1 if low>0 else -1 if high<0 else 0
            if not val or (sgn and val!=sgn):return False
            sgn=val
    return True
