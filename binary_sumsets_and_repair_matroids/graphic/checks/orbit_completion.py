"""Exact independent test of the new finite-rank orbit proof, not a Lean proof.
Tests arbitrary F2 vector families and a star subclass; no old implementation imported.
"""
from itertools import product, combinations
from collections import deque
from random import Random

def span(vs):
    W={0}
    for v in vs: W |= {x^v for x in W}
    return frozenset(W)

def subs(n):
    return [frozenset(i for i in range(n) if mask>>i&1) for mask in range(1<<n)]

def selections(gates):
    out=[]
    for p in product(*(tuple(range(-1,len(g))) for g in gates)):
        S=frozenset((i,j) for i,j in enumerate(p) if j>=0)
        W=span(gates[i][j] for i,j in S)
        if len(W)==1<<len(S): out.append((S,W))
    return out

def verify_orbit(gates, rng):
    n=len(gates); good=selections(gates)
    rho=max(len(S) for S,_ in good)
    # Starting spans include arbitrary valid choices, not just independent selections.
    init=span(rng.choice((0,)+tuple(g)) for g in gates)
    S,W=max(((T,V) for T,V in good if init<=V),key=lambda p:len(p[0]))
    # Exhaustive equal-span swaps, dropping one selected color for a free color.
    states={S}; pending=deque([S]); swaps=[]
    while pending:
        T=pending.popleft(); used={i for i,j in T}
        for i in set(range(n))-used:
            for j,x in enumerate(gates[i]):
                assert x in W # otherwise larger selection preserving init exists
                for e in T:
                    U=T-{e}|{(i,j)}
                    if span(gates[a][b] for a,b in U)!=W: continue
                    assert len(U)==len(T)
                    swaps.append((T,U,e,(i,j)))
                    if U not in states: states.add(U);pending.append(U)
    A=frozenset(i for T in states for i in range(n) if all(k!=i for k,j in T))
    WA=span(gates[i][j] for i,j in S if i in A)
    for T in states:
        free=set(range(n))-{i for i,j in T}
        V=span(gates[i][j] for i,j in T if i in A)
        assert V==WA
        for i in free: assert set(gates[i])<=V
    for T,U,e,f in swaps:
        assert e[0] in A and f[0] in A
        assert gates[f[0]][f[1]] in WA
    assert span(v for i in A for v in gates[i])==WA
    assert set(range(n))-A <= {i for i,j in S}
    assert len(S)==rho
    assert rho==(len(WA).bit_length()-1)+n-len(A)
    # All restrictions, Rado min formula and full rank submodularity.
    sets=subs(n)
    ranks={J:max(len(T) for T,V in good if all(i in J for i,j in T)) for J in sets}
    for J in sets:
        assert ranks[J]==min((len(span(v for i in A for v in gates[i])).bit_length()-1)+len(J-A) for A in sets if A<=J)
    for J in sets:
        for K in sets:
            assert ranks[J|K]+ranks[J&K]<=ranks[J]+ranks[K]
    # Quotient by a nonzero w is represented by eliminating its leading bit.
    r=max((v.bit_length() for g in gates for v in g),default=0)
    projected=0
    maximum=[V for T,V in good if len(T)==rho]
    for w in range(1,1<<r):
        bit=1<<(w.bit_length()-1)
        q=lambda x: x^w if x&bit else x
        # A projected-independent selection is also original-independent.
        oracle=max(len(T) for T,V in good if len({q(x) for x in V})==1<<len(T))
        assert oracle==max(len({q(x) for x in V}).bit_length()-1 for V in maximum)
        assert (oracle+1==rho)==all(w in V for V in maximum)
        projected+=1
    return len(states),len(swaps),len(sets)**2, len(S)<n,projected

def verify_repair(gates,r):
    R={0}
    for g in gates: R={x^y for x in R for y in (0,)+tuple(g)}
    base=max(len(T) for T,W in selections(gates));d=r-base
    Jsets=subs(r)
    rank={J:max(len(T) for T,W in selections(gates+[[1<<j] for j in J]))-base for J in Jsets}
    rad=max(min((x^y).bit_count() for y in R) for x in range(1<<r))
    assert rad==d
    deep=[x for x in range(1<<r) if min((x^y).bit_count() for y in R)==d]
    bases={J for J in Jsets if rank[J]==len(J)==d}
    for J in Jsets:
        mask=sum(1<<j for j in J)
        fixed={x^y for x in R for y in span(1<<j for j in J)}
        assert (len(fixed)==1<<r)==(rank[J]==d)
        res=max(min((x^y).bit_count() for y in fixed) for x in range(1<<r))
        assert res==d-rank[J]
        assert all(min(((x^y)&~mask).bit_count() for y in R)==res for x in deep)
    for h in deep:
        assert {J for J in Jsets if len(J)==d and h^sum(1<<j for j in J) in R}==bases
    return len(Jsets),len(bases)

def main():
    rng=Random(20261206); counts=[0]*5
    for _ in range(280):
        r=rng.randrange(1,5);n=rng.randrange(0,6)
        gates=[rng.sample(range(1<<r),rng.randrange(1,min(3,1<<r)+1)) for i in range(n)]
        c=verify_orbit(gates,rng);counts=[a+b for a,b in zip(counts,c)]
    print(f'PASS: 280 arbitrary binary families; {counts[0]} orbit states; {counts[1]} rank-preserving exchanges; {counts[2]} submodular comparisons; {counts[3]} deficient transversals; {counts[4]} projected-rank comparisons.')
    checks=bases=0
    for _ in range(120):
        r=rng.randrange(1,5);n=rng.randrange(0,5);gates=[]
        for i in range(n):
            c=rng.randrange(r+1);neigh=rng.sample(range(r+1),rng.randrange(1,min(3,r+1)+1))
            coord=lambda a: 0 if a==r else 1<<a
            gates.append(sorted({coord(c)^coord(v) for v in neigh}-{0}))
        a,b=verify_repair(gates,r);checks+=a;bases+=b
    print(f'PASS: 120 star families; {checks} free-coordinate subsets and {bases} contracted Rado bases; radius, universal and residual-rank checks.')
if __name__=='__main__':main()
