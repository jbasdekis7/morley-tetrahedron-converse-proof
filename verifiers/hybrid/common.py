"""Shared conventions: edge order, dyadic heap addresses of boxes, orbit representatives, mode table."""
from collections import Counter
import ctypes as ct
from functools import cache
import hashlib
from itertools import permutations, product
import json
import lzma
from pathlib import Path
import sys

import checked

if not __debug__:
    raise RuntimeError("Run the certificate checker with Python assertions enabled")

ARR=ct.c_int64*6
EDGES=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))

INC=tuple(tuple(e for e,p in enumerate(EDGES) if i in p) for i in range(4))

U=2**20

MODES=[
 (1,1,0,0,1), (1,1,0,0,0), (1,2,0,0,0), (2,1,0,0,0), (2,2,3,0,0),
 (4,2,4,1,0), (8,4,5,2,0), (4,2,4,1,1), (2,2,3,0,1), (2,1,0,0,1),
 (1,2,0,0,1), (1,1,4,1,1),
 (1,1,0,0,2), (1,2,2,0,3), (2,2,3,0,3), (4,2,4,1,3),
 (8,4,5,2,3),
 (8,4,5,2,1),
]

def sha(b):return hashlib.sha256(b).hexdigest()

GROUP=[tuple(EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES)
       for p in permutations(range(4))]


def representatives(n):
    for a in range(n):
        for b in range(a+1):
            for c,d,e in product(range(b+1),repeat=3):
                for f in range(a+1):
                    idx=(a,b,c,d,e,f)
                    if all(idx>=tuple(idx[k] for k in p) for p in GROUP):
                        yield idx


def order_for(v):
    order=(ct.c_int*6)()
    for p in GROUP[1:]:
        if all(v[i]==v[j] for i,j in enumerate(p)):
            i=next(i for i,j in enumerate(p) if i!=j)
            order[i]|=1<<p[i]
    return order


@cache
def ends(a):
    assert 1<=a<2**17
    w=(U-3*U//16)>>(a.bit_length()-1)
    l=3*U//16+w*(a-2**(a.bit_length()-1))
    return l,l+w

@cache
def root(a):return a>>(a.bit_length()-4)

def kids(b,e):
    return [b[:e]+(2*b[e]+side,)+b[e+1:] for side in (0,1)]

@cache
def order(base):
    return order_for(tuple(v-8 for v in base))
@cache
def roots():
    return tuple(tuple(u+8 for u in c) for c in representatives(8))
def native_box(b):
    z=[ends(a) for a in b]
    return ARR(*(r[0] for r in z)),ARR(*(r[1] for r in z)),order(tuple(map(root,b)))

def stats(l):
    a=(ct.c_uint64*2)();l.counts(a);return list(a)
