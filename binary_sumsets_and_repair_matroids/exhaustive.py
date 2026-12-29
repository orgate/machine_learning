"""Independent exhaustive tiny oracle. No saturation search or quotient computation."""
from itertools import combinations_with_replacement as bags, product
from collections import Counter
def span(xs):
    A={0}
    for x in xs: A |= {x^a for a in A}
    return A
def check(r,m):
    V=set(range(2**r)); count=Counter()
    for pairs in bags(list(bags(sorted(V),2)),m):
        if span(x for p in pairs for x in p)!=V: continue
        rows=[]
        for i in range(r):
            row=0
            for a,b in pairs:
                if a>>i&1: row^=b
                if b>>i&1: row^=a
            rows.append(row)
        H=span(rows)
        if len(H)>4: continue
        reach={0}
        for a,b in pairs: reach |= {x^t for x in reach for t in (a,b)}
        holes=V-reach
        if holes:
            assert len(H)==4
            W={x^min(holes) for x in holes}
            assert W==span(W)
            assert W=={z for z in V if {z^x for x in reach}==reach}
            assert all(min((x^y).bit_count() for y in reach)==1 for x in holes)
            assert all((reach|{x^z for x in reach}==V)==(z not in W) for z in V)
        count[len(holes)]+=1
    print(r,m,sum(count.values()),dict(sorted(count.items())))
print('r m accepted {hole count: frequency}')
for r in range(4):
    for m in range(5): check(r,m)
check(4,2)
