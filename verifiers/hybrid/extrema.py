"""Exact extrema of the diagonal Gram equation on a rectangular three-edge face."""
from itertools import product

U=2**20


def extrema(r,box):
    clipped=tuple((max(l,r),u) for l,u in box)
    assert all(l<=u for l,u in clipped)
    levels=sorted({r,*[a for lu in clipped for a in lu]})
    for left,right in zip(levels,levels[1:]+[levels[-1]]):
        mid=left+right
        fixed=[r]
        for lo,hi in clipped:
            if 2*lo>=mid:
                fixed.append(lo)
            elif 2*hi<=mid:
                fixed.append(hi)
        n,d=sum(fixed),len(fixed)
        if d*left<=n<=d*right:
            y=[r*d,*[min(max(n,d*l),d*h) for l,h in clipped]]
            assert sum(y)==4*n
            minimum=4*(d*sum(v*v for v in fixed)-n*n)
            assert d*minimum==4*sum(a*a for a in y)-sum(y)**2
            break
    else:
        raise ArithmeticError((r,clipped))
    maximum=max(4*sum(v*v for v in (r,*q))-(r+sum(q))**2 for q in product(*clipped))
    return minimum,d,maximum

def bounds(box):
    lo,hi=3*U//16,min(U//2,*(u for _,u in box))
    if hi<lo:
        return None
    amin,den,_=extrema(hi,box)
    if amin>hi*U*den or extrema(lo,box)[2]<=lo*U:
        return None
    # Each successful probe provides a certified endpoint independently.
    # A lower probe uses the exact minimum and an upper probe the exact maximum.
    base=lo
    top=hi
    while top-base>1:
        b=(base+top)//2
        low,den,_=extrema(b,box)
        if low>=b*U*den:
            base=b
        else:
            top=b
    l=base
    base,top=lo,hi
    while top-base>1:
        b=(base+top)//2
        if extrema(b,box)[2]<=b*U:
            top=b
        else:
            base=b
    return l,top
