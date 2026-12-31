"""Independent GF(2) tests for Sections 5 and 6. Run with Python 3.10+."""
from itertools import combinations
from functools import lru_cache
if not __debug__: raise SystemExit("Run without -O")

def bits(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1

def subsets(x):
    y=x
    while True:
        yield y
        if not y: return
        y=(y-1)&x

def rank(rows):
    piv={}
    for r in rows:
        while r:
            j=r.bit_length()
            if j not in piv:
                piv[j]=r
                break
            r ^= piv[j]
    return len(piv)

def edges(n):
    return [1<<i | 1<<j for i,j in combinations(range(n),2)]

@lru_cache(None)
def mons(n,d):
    return [sum(1<<i for i in s) for k in range(d+1) for s in combinations(range(n),k)]

@lru_cache(50000)
def evaluate(n,d,x):
    return sum(1<<i for i,m in enumerate(mons(n,d)) if x&m==m)

def subdiv(n,E):
    # Enumerate edge sets first. The odd-degree vertices must be absent,
    # and the original vertex indicators are constant on selected edges.
    m=n+len(E)
    points=[]
    for y in range(1<<len(E)):
        odd=0
        chosen=[E[i] for i in bits(y)]
        for e in chosen: odd ^= e
        for x in subsets(((1<<n)-1)^odd):
            if all((x&e) in (0,e) for e in chosen):
                points.append(x | y<<n)
    for d in range(4):
        rows=[evaluate(m,d,x) for x in points]
        r=rank(rows)
        assert r==rank(row for row,x in zip(rows,points) if n-(x & ((1<<n)-1)).bit_count()<=2*d)
    loc={t:i for i,t in enumerate(mons(m,4))}
    q=[[] for _ in range(m)]
    for j,e in enumerate(E,n):
        for i in bits(e):
            q[i].append(1<<i | 1<<j)
            q[j].append(1<<i | 1<<j)
    # XOR is required when Boolean multiplication collapses distinct terms.
    products=[]
    for t in mons(m,2):
        for eq in q:
            v=0
            for edge in eq: v ^= 1<<loc[t|edge]
            products.append(v)
    size=len(mons(m,3))
    assert rank(products)-rank(v>>size for v in products)==size-r,(n,E)

def subcubic(n,E):
    adj=[0]*n
    for e in E:
        for i in bits(e): adj[i]|=e^(1<<i)
    if any(a.bit_count()>3 for a in adj):return 0
    allrows=[]; samples=[]
    for s in range(1<<n):
        if any((adj[i]&s).bit_count()%2 for i in bits(s)):continue
        row=evaluate(n,3,s)
        allrows.append(row)
        cycle=s & sum(1<<i for i in bits(s) if adj[i]&s)
        if not cycle:
            if s.bit_count()<=3:samples.append(row)
        elif (s^cycle).bit_count()<=1:
            seen=cycle&-cycle
            while True:
                old=seen
                for i in bits(old): seen |= adj[i]&cycle
                if seen==old:break
            if seen==cycle:samples.append(row)
    assert rank(allrows)==rank(samples),(n,E)
    return 1

def ladder():
    B={7,13,23,29,35,37,39,43,49,51,57,77,83,89,101,105,147,165}
    def rot(x):return min(((x<<i)|(x>>(10-i)))&1023 for i in range(10))
    target=[521,14,38]
    assert sum(rot(t) in B for t in target)%2==1
    nbr=[[(i+j)%10 for j in [1,5,9]] for i in range(10)]
    pts=tests=0
    for s in range(1024):
        if all(sum((s>>j)&1 for j in nbr[i])%2==0 for i in bits(s)):
            assert sum(s&t==t for t in target)%2==0
            pts+=1
    for i in range(10):
        for t in mons(10,2):
            assert sum(rot(t|(1<<i)|(1<<j)) in B for j in nbr[i])%2==0
            tests+=1
    assert (pts,tests)==(108,560)
    print('M10 passed',pts,tests,flush=True)

if __name__=='__main__':
    ladder()
    a=b=0
    for n in range(7):
        pairs=edges(n)
        for mask in range(1<<len(pairs)):
            E=[pairs[i] for i in bits(mask)]
            if n<=5:
                subdiv(n,E)
                a+=1
            b+=subcubic(n,E)
        print('Through',n,'vertices, subdivision graphs',a,'subcubic graphs',b,flush=True)

def local_complement_test():
    total=0
    for n in range(1,6):
        pairs=edges(n)
        for g in range(1<<len(pairs)):
            adj=[0]*n
            for i in bits(g):
                for v in bits(pairs[i]):adj[v] |= pairs[i]^(1<<v)
            for j in range(n):
                new=adj.copy()
                for i in bits(adj[j]):new[i]^=adj[j]^(1<<i)
                for x in range(1<<n):
                    y=x if (adj[j]&x).bit_count()%2 else x^(1<<j)
                    for v in range(n):
                        assert (((x>>v)&1)*((adj[v]&x).bit_count()%2) ==
                                ((y>>v)&1)*((new[v]&y).bit_count()%2))
                    total+=1
    print("Local complementation generator tests (graph, pivot, vector):",total)

if __name__=='__main__':local_complement_test()
