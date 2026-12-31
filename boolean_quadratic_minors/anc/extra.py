"""Fresh checks using integer bit vectors. Python >= 3.10."""
from itertools import product, combinations
from regression import coeffs, comp_moment, moment
if not __debug__: raise SystemExit("Enable assertions")

def basis(rows):
    b={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j not in b:
                b[j]=r
                break
            r^=b[j]
    return list(b.values())

def bits(s):
    while s:
        yield (s&-s).bit_length()-1
        s &= s-1

def check(A, trace=False):
    n=len(A)
    mons=[sum(1<<i for i in c) for d in range(5) for c in combinations(range(n),d)]
    ix={m:i for i,m in enumerate(mons)}
    def mult(r,t):
        v=0
        for j in bits(r): v ^= 1<<ix[mons[j]|t]
        return v
    q=basis(sum(1<<ix[(1<<i)|(1<<j)] for j in bits(a)) for i,a in enumerate(A))
    N=sum(m.bit_count()<=3 for m in mons)
    points=[x for x in range(1<<n) if all((x&A[i]).bit_count()%2==0 for i in bits(x))]
    rank=len(basis(sum(1<<i for i,m in enumerate(mons[:N]) if x&m==m) for x in points))
    sem=N-rank
    st=basis(mult(r,t) for r in q for t in mons if t.bit_count()<=2)
    low=[r for r in st if r.bit_length()<=N]
    if not trace:
        assert len(low)==sem
        return
    p=sum(1<<ix[s] for s in (521,14,38))
    ordinary=q
    hist=[]
    while True:
        hist.append(len(ordinary))
        # For each variable separately intersect its image with degree <=3.
        acc=ordinary.copy()
        for i in range(n):
            acc.extend(r for r in basis(mult(r,1<<i) for r in ordinary) if r.bit_length()<=N)
        nxt=basis(acc)
        if len(nxt)==len(ordinary): break
        ordinary=nxt
    print("One-variable multiplication, degree checked after reduction:",hist)
    seq=[]
    while True:
        seq.append((len(q),len(basis(q+[p]))==len(q)))
        full=basis(q+[mult(r,1<<i) for i in range(n) for r in q])
        new=[r for r in full if r.bit_length()<=N]
        if len(new)==len(q): break
        q=new
    print("M10 ambient, feasible, rank, semantic, full, quartic, static:",N,len(points),rank,sem,len(st),len(st)-len(low),len(low))
    print("Projected rounds (dimension, contains P), starting at generator span:",seq)
    assert (N,len(points),rank,sem,len(st),len(low))==(176,108,95,81,279,80)
    assert hist==[9,79] and seq==[(9,False),(79,False),(80,False),(81,True)]
    assert len(basis(low+[p]))==81 and seq[-1]==(81,True)

check([sum(1<<((i+j)%10) for j in (-1,1,5)) for i in range(10)],True)
graphs=0
for n in range(5):
    E=list(combinations(range(n),2))
    for s in range(1<<len(E)):
        A=[0]*n
        for k in bits(s):
            u,v=E[k]
            A[u]|=1<<len(A); A[v]|=1<<len(A)
            A.append((1<<u)|(1<<v))
        check(A)
        graphs+=1
print("Once-subdivision equality including empty graph:",graphs)
count=0
for n in range(4):
    for C in product(range(1<<n),repeat=n):
        for ell,T in product(range(1<<n),repeat=2):
            cs=coeffs(C,ell,T)
            for J in range(1<<n):
                assert moment(C,ell,J,T)==comp_moment(C,J,cs)
                count+=1
print("All C, ell, T, J through n=3:",count)
