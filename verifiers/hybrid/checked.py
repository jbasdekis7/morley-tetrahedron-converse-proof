"""Certificate streams (unsigned base-128 integers) and the determinant scores of the dual leaves."""
import lzma

import validator

if not __debug__:
    raise RuntimeError("Run the certificate checker with Python assertions enabled")

class Stream:
    def __init__(self,data):self.data=data;self.pos=0
    def nat(self):
        n=0
        for shift in range(0,64,7):
            b=self.data[self.pos];self.pos+=1;n|=(b&127)<<shift
            if b<128:return n
        raise ValueError("overlong hint")
    def skip(self,op):
        if op==126:
            for _ in range(10):self.nat()
        elif op==127:
            for _ in range(2*self.nat()):self.nat()
        elif op%16==2:self.nat()

def nat(n):
    b=bytearray()
    while n>=128:b.append((n&127)|128);n>>=7
    return bytes(b)+bytes([n])

def load(folder):
    return tuple(lzma.decompress((folder/file).read_bytes()) for file in ("tree.xz","hints.xz"))

def det(a):
    if not a:return 1
    if len(a)==1:return a[0][0]
    return sum((-1)**i*t*det([r[:i]+r[i+1:] for r in a[1:]]) for i,t in enumerate(a[0]))

def scores(mat,rows,cols):
    d=[[mat[4*r+c]-mat[4*r+cols[0]] for r in rows] for c in cols[1:]]
    w=[abs(det([v[:i]+v[i+1:] for v in d])) for i in range(len(rows))]
    return [sum(a*mat[4*r+j] for a,r in zip(w,rows)) for j in range(4)]
