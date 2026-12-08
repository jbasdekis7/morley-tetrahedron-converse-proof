"""Walk the certificate: one byte per tree node in preorder, hints consumed in step."""
from functools import cache
import itertools
from common import *

DIST,ENLARGE=121,122

def unpack(folder):
    tr,h=checked.load(folder);info=json.loads((folder/"manifest.json").read_bytes())
    assert (sha(tr),sha(h))==(info["tree_sha256"],info["hints_sha256"])
    return tr,h,info

def visits(folder,canonical):
    tr,h,meta=unpack(folder);side=checked.Stream(h);pos=0
    selected=meta["root_subset"];ids=range(len(canonical)) if selected=="all" else selected
    for i in ids:
        base=canonical[i];stack=[base]
        while stack:
            b=stack.pop();op=tr[pos];at=pos;pos+=1
            if 128<=op<=133:
                L,R=kids(b,op-128);stack.extend((R,L));continue
            src=b
            if op==ENLARGE:
                z=side.nat();assert 0<z<16**6;src=tuple(a>>((z>>(4*e))&15) for e,a in enumerate(b))
                assert all(v>=8 and root(v)==base[e] for e,v in enumerate(src))
                op=side.nat();assert op!=ENLARGE
            if op==DIST:payload=(side.nat(),side.nat())
            else:
                start=side.pos;side.skip(op);payload=h[start:side.pos]
            yield at,base,b,src,op,payload
    assert pos==len(tr) and side.pos==len(h)

@cache
def coverage(m):
    allv=(1<<(m**4))-1;mp=[0]*(4*m+6*m*m)
    for z,t in enumerate(itertools.product(range(m),repeat=4)):
        bit=1<<z
        for i,j in enumerate(t):mp[i*m+j]|=bit
        for e,(i,j) in enumerate(EDGES):mp[4*m+(e*m+t[i])*m+t[j]]|=bit
    return allv,mp
