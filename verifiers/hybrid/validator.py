"""Exact integer checks for the ten-weight polynomial leaves and the dyadic box geometry."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run the certificate checker with Python assertions enabled")

U=1048576

EDGES=tuple(combinations(range(4),2))

INC=tuple(tuple(e for e,pair in enumerate(EDGES) if i in pair) for i in range(4))

GROUP=tuple(tuple(EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES) for p in permutations(range(4)))


@lru_cache(maxsize=None)
def endpoint(b):
    if b==1:
        return 196608,U
    l,h=endpoint(b//2)
    middle=(l+h)//2
    return (middle,h) if b%2 else (l,middle)

def root_tuples():
    for a in range(8):
        for b in range(a+1):
            for c,d,e in product(range(b+1),repeat=3):
                for f in range(a+1):
                    v=a,b,c,d,e,f
                    if all(v>=tuple(v[k] for k in p) for p in GROUP):
                        yield v

def edge_bounds(cell,box):
    result=list(map(list,map(endpoint,box)))
    order=set()
    for p in GROUP[1:]:
        if tuple(cell[k] for k in p)==cell:
            i=next(i for i,j in enumerate(p) if i!=j)
            order.add((i,p[i]))
    for i,j in sorted(order):
        result[i][0]=max(result[i][0],result[j][0])
        result[j][1]=min(result[i][1],result[j][1])
    assert all(a<=b for a,b in result)
    return tuple(map(tuple,result))

def quadratic(t,a,b,c):
    return (a-t)**2+(b-t)**2+(c-t)**2+(a-b)**2+(a-c)**2+(b-c)**2-t*U

def guards(row,t):
    u=[(a+b)//2 for a,b in row]
    for _ in range(3):
        for i,(l,h) in enumerate(row):
            u[i]=max(l,min(h,(t+u[(i+1)%3]+u[(i+2)%3])//3))
    g=[2*(4*v-t-sum(u)) for v in u]
    lower=quadratic(t,*u)+sum(min(k*(l-v),k*(h-v)) for k,v,(l,h) in zip(g,u,row))
    upper=max(quadratic(t,*v) for v in product(*row))
    return 6*t<=U+2*sum(l for l,_ in row) and lower>0,upper<0

@lru_cache(maxsize=8192)
def scales(row):
    start,end=3*U//16,min(U//2,min(b for _,b in row))
    proposed=[]
    for j in range(2):
        l,h=start,end
        for _ in range(8):
            t=(l+h)//2
            ok=guards(row,t)[j]
            if ok==(j==0):
                l=t
            else:
                h=t
        proposed.append(l if j==0 else h)
    l,h=proposed
    assert l<=h and (l==start or guards(row,l)[0]) and (h==end or guards(row,h)[1])
    return l,h

def coefficients(x,s,w):
    # Direct pair-difference formula for N, independent of the producer's 4 dot - sum sum template.
    assert len(w)==10 and all(type(i)==int for i in w)
    z=Counter()
    den=4*U
    p=tuple(tuple(6+i if i==j else EDGES.index(tuple(sorted((i,j)))) for j in range(4)) for i in range(4))
    def add(k,indices):
        z[tuple(sorted(indices))]+=k*den**(4-len(indices))
    for i,j in [*((i,i) for i in range(4)),*EDGES]:
        if i==j:
            k=w[i]
            add(-k,[6+i])
            prefix=[]
        else:
            e=EDGES.index((i,j))
            k=w[4+e]
            add(k,[e,e,e])
            add(-3*k,[e,6+i,6+j])
            prefix=[6+i,6+j]
            k*=2
        for a,b in EDGES:
            for u,v,sign in ((a,a,1),(a,b,-1),(b,a,-1),(b,b,1)):
                add(sign*k,[*prefix,p[i][u],p[j][v]])
    box=[*x,*s]
    modes=Counter()
    for mon,k in z.items():
        if not k:
            continue
        terms={0:k}
        for i in mon:
            l,h=box[i]
            bit=1<<(2*i)
            out=Counter()
            for addr,v in terms.items():
                deg=(addr//bit)%4
                assert deg<3
                out[addr]+=2*(l+h)*v
                if deg:
                    out[addr+bit]+=(h-l)*v
                    out[addr-bit]+=(h-l)*v
                else:
                    out[addr+bit]+=2*(h-l)*v
            terms=out
        modes.update(terms)
    return modes

def margin(x,s,w):
    modes=coefficients(x,s,w)
    v=modes.pop(0,0)
    radius=sum(map(abs,modes.values()))
    return v-radius,-v-radius
