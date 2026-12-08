"""Pure-Python check of a distance leaf from its list of certified dyadic scale rectangles."""
from functools import cache
from itertools import product
import independent as ind
from witness import *

def decode(k):
    n=1<<(k.bit_length()-1)
    return n,k-n

@cache
def rect_masks(m):
    bits,fine=coverage(m);q=2*m-1
    bands=[]
    for k in range(1,2*m):
        t,j=decode(k)
        bands.append(range(j*(m//t),(j+1)*(m//t)))
    masks=[]
    for i in range(4):
        for b in bands:masks.append(sum(fine[i*m+j] for j in b))
    for e in range(6):
        for p in bands:
            for r in bands:masks.append(sum(fine[4*m+(e*m+a)*m+b] for a in p for b in r))
    return bits,masks

def free_domain(s,m):
    bits,fine=coverage(m)
    cells=[[ind.subcell(b,i,m) for i in range(m)] for b in s]
    for e,(i,j) in enumerate(EDGES):
        for p,a in enumerate(cells[i]):
            for r,b in enumerate(cells[j]):
                if 3*a[0]>=4*b[1] or 3*b[0]>=4*a[1]:bits&=~fine[4*m+(e*m+p)*m+r]
    if 24*sum(b[0] for b in s)<=23*U:
        for p,t in enumerate(product(*cells)):
            if 24*sum(v[1] for v in t)<=23*U:bits&=~(1<<p)
    return bits

def verify(src,mode,code,ids):
    m,n,q,adv,p=MODES[mode];assert p==1
    frm=ind.init(src,adv)
    if code==1:return frm is None
    if code!=2 or frm is None:return False
    x,s=frm;B=2*m-1;_,masks=rect_masks(m);rem=free_domain(s,m)
    for k in ids:
        if not 0<=k<len(masks):return False
        rem&=~masks[k]
        if k<4*B:
            i,t=divmod(k,B);d,j=decode(t+1)
            if ind.row_atom(x,s,i,j,d,q)[1] is not None:return False
        else:
            e,t=divmod(k-4*B,B*B);a0,a1=divmod(t,B);i,j=EDGES[e];a,b=EDGES[5-e]
            n0,j0=decode(a0+1);n1,j1=decode(a1+1)
            si,ri=ind.row_atom(x,s,i,j0,n0,q);sj,rj=ind.row_atom(x,s,j,j1,n1,q)
            if ri is None or rj is None:continue
            if 3*si[0]>=4*sj[1] or 3*sj[0]>=4*si[1]:continue
            edge=ind.cut(ind.cut(ri[j],rj[i]),(max(si[0],sj[0]),ind.isqrt(4*si[1]*sj[1])+1))
            if edge[0]>edge[1]:continue
            u,v=ind.minus(ri[a],rj[a]),ind.minus(ri[b],rj[b])
            if not all(ind.tensor(si,sj,ind.subcell(edge,h,n),u,v) for h in range(n)):return False
    return not rem
