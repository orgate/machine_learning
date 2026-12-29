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
def reduce(v,b):
    for p,u in sorted(b.items(),reverse=True):
        if v>>p&1: v^=u
    return v
def span(xs):
    out={0}
    for v in xs: out |= {u^v for u in out}
    return out
def reach(pairs):
    s={0}
    for a,b in pairs: s={u^v for u in s for v in (0,a,b)}
    return s
def omrows(pairs,r):
    ans=[]
    for i in range(r):
        v=0
        for a,b in pairs:
            v^=(b if a>>i&1 else 0)^(a if b>>i&1 else 0)
        ans.append(v)
    return ans
def rank2_check(pairs,r):
    # Ambient equals endpoint span. Work in original coords with quotient representatives.
    if len(basis(v for p in pairs for v in p))!=r: return None
    if len(basis(omrows(pairs,r)))>2: return None
    m=len(pairs)
    J=max(range(1<<m),key=lambda s:(s.bit_count()-len(basis(v for i,p in enumerate(pairs) if s>>i&1 for v in p)),s.bit_count()))
    W=basis(v for i,p in enumerate(pairs) if J>>i&1 for v in p)
    Q=[tuple(reduce(v,W) for v in p) for i,p in enumerate(pairs) if not J>>i&1]
    Vq={reduce(h,W) for h in range(1<<r)}
    assert reach([p for i,p in enumerate(pairs) if J>>i&1])==span(W.values())
    for K in range(1,1<<len(Q)):
        assert len(basis(v for i,p in enumerate(Q) if K>>i&1 for v in p))>=K.bit_count()+1
    O=basis(omrows(Q,r))
    if len(O)==0:
        assert reach(Q)==Vq
        pred=set()
    else:
        assert len(O)==2 and len(Q)+1==r-len(W)
        u,v=O.values()
        # Evaluate functional on standard dual coords (including redundant pivot coords).
        h=0
        for i in range(r):
            l=1<<i
            q=0
            for a,b in Q: q^=dot(l,a)&dot(l,b)
            f=q^(dot(l,u)&dot(l,v))^dot(l,u)^dot(l,v)
            h|=f<<i
        assert h in Vq and h not in reach(Q)
        pred={h}
    holes=set(range(1<<r))-reach(pairs)
    assert holes=={x for x in range(1<<r) if reduce(x,W) in pred}
    return bool(holes)
def main():
    rng=Random(20261230)
    ok=zero=hole=0
    # Include low-rank examples with cancellations, arbitrary rank, degenerate pairs,
    # saturated families, plus shared endpoint stars.
    for _ in range(16000):
        r=rng.randrange(1,7); m=rng.randrange(1,8)
        pairs=[(rng.randrange(1<<r),rng.randrange(1<<r)) for i in range(m)]
        if _%4==0:
            a=rng.randrange(1<<r); pairs=[(a,b) for _,b in pairs]
        if _%4==1: pairs+=pairs[:rng.randrange(0,len(pairs)+1)]
        h=rank2_check(pairs,r)
        if h is not None:
            ok+=1
            if h: hole+=1
            else: zero+=1
    print(f'A rank<=2 saturation/quotient/classification: {ok} accepted cases ({hole} nonempty hole cosets, {zero} full); 16000 generated.')
    S=reach([(0,1),(0,1),(2,4)])
    assert S=={0,1,2,3,4,5}
    print('A frozen manuscript example: exactly SIX reachable masks, not eight:',sorted(S))
if __name__=='__main__': main()
