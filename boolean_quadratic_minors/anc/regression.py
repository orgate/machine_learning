"""Independent, finite certificate regressions. Not universal proofs, not Lean."""
from itertools import product, combinations
from random import Random
def par(x): return x.bit_count()&1
def dot(x,y): return par(x&y)
def basis(xs):
    b={}
    for v in xs:
        for p,u in sorted(b.items(),reverse=True):
            if v>>p&1: v^=u
        if v: b[v.bit_length()-1]=v
    return b
def matminor(rows,I,K):
    # I,K are lists of *retained* row/column indices (not deleted).
    assert len(I)==len(K)
    return int(len(basis(sum(((rows[i]>>j)&1)<<k for k,j in enumerate(K)) for i in I))==len(I))
def moment(rows,ell,J,T):
    n=len(rows); val=0
    for x in range(1<<n):
        if x&~J or x&T!=T: continue
        if all(dot(rows[i],x)==(ell>>i&1) for i in range(n) if J>>i&1): val^=1
    return val
def coeffs(rows,ell,T):
    # Direct combinatorial expansion of at most 2|T| exceptions.
    n=len(rows); t=T.bit_count(); out=[]
    for I in range(1<<n):
        if T&~I or I.bit_count()>2*t: continue
        cols=[i for i in range(n) if I>>i&1]
        for K in range(1<<n):
            if K.bit_count()!=len(cols): continue
            rr=[i for i in range(n) if K>>i&1]; alpha=0
            for f in product([-1]+cols,repeat=len(rr)):
                # Each column outside T occurring in I must repeat, so not double-counted.
                if any(f.count(j)<2 for j in cols if not T>>j&1): continue
                p=1
                for i,j in zip(rr,f): p&=(1^(ell>>i&1)) if j==-1 else (rows[i]>>j&1)
                alpha^=p
            if alpha: out.append((I,K))
    return out
def comp_moment(rows,J,cs):
    n=len(rows); out=0
    for I,K in cs:
        if (I|K)&~J: continue
        r=[i for i in range(n) if (J&~K)>>i&1]
        c=[i for i in range(n) if (J&~I)>>i&1]
        out^=matminor(rows,r,c)
    return out
def main():
    rng=Random(20261230)
    # Verify exact compound truncation coefficients from the actual moment expansion.
    count=0
    for n in range(1,6):
        for _ in range(15):
            C=[rng.randrange(1<<n) for i in range(n)]; ell=rng.randrange(1<<n)
            for T in range(1<<n):
                if T.bit_count()>2: continue
                cs=coeffs(C,ell,T)
                for J in range(1<<n):
                    assert moment(C,ell,J,T)==comp_moment(C,J,cs),(n,C,ell,T,J,cs)
                    count+=1
    print(f'B complementary-minor expansion: {count} exact comparisons, sampled unrestricted C, degrees 0..2, fixed RHS.')
    # Exhaustively check quadratic theorem for all simple graphs on <=5 vertices.
    graphs=0
    for n in range(1,6):
        E=list(combinations(range(n),2)); mons=[s for s in range(1<<n) if s.bit_count()<=2]
        for edgeMask in range(1<<len(E)):
            C=[0]*n
            for k,(i,j) in enumerate(E):
                if edgeMask>>k&1: C[i]|=1<<j; C[j]|=1<<i
            ev=[]; qs=[]
            for x in range(1<<n):
                if all(not(x>>i&1) or not dot(C[i],x) for i in range(n)):
                    ev.append(sum((1<<t) for t,s in enumerate(mons) if x&s==s))
            for i in range(n):
                qs.append(sum((1<<t) for t,s in enumerate(mons) if (s>>i&1 and dot(C[i],s))))
            assert len(basis(ev))+len(basis(qs))==len(mons)
            graphs+=1
    print(f'B quadratic completeness: {graphs} labelled graphs, n=1..5; exact GF(2) ranks.')
if __name__=='__main__': main()
