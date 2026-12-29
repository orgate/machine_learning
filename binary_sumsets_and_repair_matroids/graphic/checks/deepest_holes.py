"""Exact finite regression tests, independent of Lean, for the strengthened paper.
All maximum transversals, targets and free-coordinate sets are enumerated on small inputs.
"""
from itertools import product
from random import Random


def rank(vs):
    b = {}
    for v in vs:
        while v:
            k = v.bit_length()-1
            if k in b: v ^= b[k]
            else:
                b[k] = v
                break
    return len(b)


def coord(v): return 0 if v == 0 else 1 << (v-1)

def span(vs):
    out = {0}
    for v in vs: out |= {x ^ v for x in out}
    return frozenset(out)

def reach(sets):
    out = {0}
    for S in sets: out = {x ^ v for x in out for v in S}
    return out

def max_spaces(sets):
    best = -1
    spaces = set()
    for choice in product(*sets):
        v = [x for x in choice if x]
        if len(v) < best or rank(v) != len(v): continue
        if len(v) > best: best, spaces = len(v), set()
        spaces.add(span(v))
    return best, spaces


def projection(w, x):
    return x ^ w if w and x & (1 << (w.bit_length()-1)) else x


def partitions(n):
    # Root is in the first block; add the next vertex to each existing block
    # or to a new final block. Each unordered partition appears exactly once.
    if n == 1:
        yield (1,)
        return
    b = 1 << (n-1)
    for P in partitions(n-1):
        yield P+(b,)
        for i in range(len(P)):
            yield P[:i]+(P[i]|b,)+P[i+1:]


def check(r, stars, rng):
    g = len(stars)
    sets = [[0]+[coord(c)^coord(v) for v in ns] for c,ns in stars]
    U = set(range(1<<r))
    R = reach(sets)
    rho, spaces = max_spaces(sets)
    d = r-rho
    assert set.union(*(set(S) for S in spaces)) == R
    L = set.intersection(*(set(S) for S in spaces))
    # Direct projection-rank test for periods. A rank drop is exactly one.
    for w in U - {0}:
        rho_w, _ = max_spaces([sorted(set(projection(w,v) for v in S)) for S in sets])
        assert rho_w == rho - (w in L)
    period = {w for w in U if {x^w for x in R} == R}
    assert period == L
    distances = [min((x^y).bit_count() for y in R) for x in range(1<<r)]
    H = {x for x in U if distances[x] == d}
    assert max(distances) == d and H
    # Independent partition-distance formula from parity-constrained orientations.
    hyperedges = [(1<<c)|sum(1<<v for v in ns) for c,ns in stars]
    shift = 0
    for c,_ in stars: shift ^= coord(c)
    partition_data=[]
    for P in partitions(r+1):
        inside = [sum(e&b==e for e in hyperedges) for b in P]
        crossing = g-sum(inside)
        partition_data.append((P,inside,crossing))
    assert d == max(len(P)-1-cross for P,inside,cross in partition_data)
    for x in U:
        p = (x^shift)<<1
        bound = max(sum(((p&b).bit_count()+k)%2 for b,k in zip(P[1:],inside[1:]))-cross
                    for P,inside,cross in partition_data)
        assert distances[x] == bound
    h = min(H)
    assert H == {h^w for w in L}
    # All deepest targets share exactly the same minimum repairs.
    B = {e for e in U if e.bit_count()==d and h^e in R}
    for z in H:
        assert {e for e in U if e.bit_count()==d and z^e in R} == B
    for z in H:
        assert all(any(b&e==b for b in B) for e in U if z^e in R)
    # Universal-coordinate subsets are exactly spanning sets of repair matroid;
    # independently check its rank via the enlarged transversal problem.
    for J in U:
        Q = {x^e for x in R for e in U if e&J==e}
        brank = max((J&b).bit_count() for b in B)
        rhoJ, _ = max_spaces(sets+[[0,coord(j)] for j in range(1,r+1) if J&coord(j)])
        assert rhoJ == rho+brank
        assert (Q==U) == any(b&J==b for b in B)
        residual = [min((x^y).bit_count() for y in Q) for x in range(1<<r)]
        assert residual[h] == max(residual) == d-brank
        assert all(residual[z] == d-brank for z in H)
    # Nonadditive monotone set cost (coordinate weights + pair penalties).
    weights = [rng.randrange(5) for _ in range(r)]
    pairs = [(1<<i|1<<j, rng.randrange(7)) for i in range(r) for j in range(i+1,r)]
    c = [sum(weights[i] for i in range(r) if e>>i&1)+sum(w for p,w in pairs if e&p==p) for e in range(1<<r)]
    ds = [min(c[x^y] for y in R) for x in range(1<<r)]
    assert max(ds) == ds[h] == min(c[b] for b in B)
    assert all(ds[z]==ds[h] for z in H)
    return len(H), len(L), len(B), len(U), rho<g, len(H)>1

if __name__=='__main__':
    rng = Random(20261203)
    totals = [0]*6
    # Small bounds keep fully enumerating enlarged transversals inexpensive.
    for _ in range(320):
        r = rng.randint(1,5); g = rng.randint(0,5)
        stars = []
        for i in range(g):
            c = rng.randrange(r+1)
            ns = rng.sample([v for v in range(r+1) if v!=c], rng.randint(1,min(r,3)))
            stars.append((c,ns))
        totals = [a+b for a,b in zip(totals, check(r,stars,rng))]
    print('PASS: 320 exact star instances, seed=20261203')
    print('deepest targets=%d; periods=%d; repair bases=%d; free-coordinate sets=%d; deficient transversals=%d; multiple deepest targets=%d' % tuple(totals))
    print('PASS: deepest-hole coset, projection-rank period test, common repair bases, universal-set characterization, residual-radius rank profile, nonadditive monotone costs, and the prior-art partition distance formula')
