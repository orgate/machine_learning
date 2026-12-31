"""Exhaustive n=4 comparison of the weighted moment and minor formulas.
Python 3.10+. Each bit represents one of 2^20 possible (C,ell) inputs.
The bit number is the row-major little-endian matrix mask plus 65536*ell.
"""
from itertools import product
from functools import lru_cache
if not __debug__: raise SystemExit("Run without -O")
N=4
FULL=(1<<(1<<20))-1
def var(k):
    block=1<<(1<<k)
    return FULL//(block+1)*block
def bits(s):return [i for i in range(N) if s>>i&1]
def subs(s):return [i for i in range(16) if i&s==i]
def xor(xs):
    z=0
    for x in xs:z^=x
    return z
C=[[var(4*i+j) for j in range(N)] for i in range(N)]
L=[var(16+i) for i in range(N)]

@lru_cache(None)
def det(rows,cols):
    if rows==0:return FULL
    i=bits(rows)[0]
    return xor(C[i][j]&det(rows^(1<<i),cols^(1<<j)) for j in bits(cols))

def coefficient(t,i,k):
    # Constant encoded as -1. Each variable in i outside t must recur.
    z=0
    for h in product([-1]+bits(i),repeat=k.bit_count()):
        if any(h.count(j)<2 for j in bits(i^t)):continue
        v=FULL
        for r,j in zip(bits(k),h):
            v &= FULL^L[r] if j==-1 else C[r][j]
        z ^= v
    return z

def direct(j,d,x):
    a=FULL
    for r in bits(j):
        row=L[r]^xor(C[r][s] for s in bits(x))
        a &= row if (d&~x)>>r&1 else FULL^row
    return a

raw=modified=selectors=0
for t in range(16):
    rhs=[0]*16
    for i in range(16):
        if t&~i or i.bit_count()>2*t.bit_count():continue
        for k in range(16):
            if i.bit_count()!=k.bit_count():continue
            a=coefficient(t,i,k)
            for j in range(16):
                if (i|k)&~j==0:
                    rhs[j]^=a&det(j^k,j^i)
    for j in range(16):
        for d in subs(j):
            lhs=xor(direct(j,d,x) for x in subs(j) if t&x==t)
            expected=xor(rhs[j^u] for u in subs(d))
            if lhs!=expected:
                bad=lhs^expected
                raise AssertionError((t,j,d,(bad&-bad).bit_length()-1))
            if d==0:raw+=1<<20
            modified+=1<<20
            selectors+=xor(det(j^u,j^u) for u in subs(d)).bit_count()
print("n=4 raw:",raw,"including all toggles:",modified,"nonsingular subset:",selectors)
