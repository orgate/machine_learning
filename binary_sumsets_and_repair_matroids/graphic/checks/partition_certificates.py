"""Check a tight partition certificate from the terminal augmenting closure.
Independent of Lean; finite regression tests, not an unconditional proof.
"""
from collections import deque
from random import Random
from construct_deepest import coord, coefficients, max_transversal, forest_blocks
from deepest_holes import reach, max_spaces


def certificate(r, stars):
    sets = [[0] + [coord(c)^coord(v) for v in ns] for c, ns in stars]
    selected = max_transversal(sets)
    used = sorted(selected)
    decode = coefficients([selected[i] for i in used])
    A = set(range(len(stars))) - selected.keys()
    todo = deque(A)
    while todo:
        i = todo.popleft()
        for x in sets[i]:
            mask = decode(x)
            assert mask is not None, 'augmenting terminal at maximum selection'
            for k, j in enumerate(used):
                if mask >> k & 1 and j not in A:
                    A.add(j); todo.append(j)
    internal = [selected[i] for i in used if i in A]
    blocks = forest_blocks(r, internal)
    def label(v):
        return next((i+1 for i,b in enumerate(blocks) if b & coord(v)),0)
    crossing = {i for i,(c,ns) in enumerate(stars) if any(label(c)!=label(v) for v in ns)}
    assert crossing == set(range(len(stars))) - A
    defect = r-len(selected)
    assert len(blocks) == len(crossing)+defect
    target = 0
    for i in crossing: target ^= coord(stars[i][0])
    for b in blocks: target ^= b & -b
    return sets, selected, blocks, crossing, target, defect

if __name__ == '__main__':
    rng=Random(20261205)
    comparisons=0; nonfull=0; nonzero_cross=0
    for _ in range(1000):
        r=rng.randint(1,7);g=rng.randint(0,6)
        stars=[(c,rng.sample([v for v in range(r+1) if v!=c],rng.randint(1,min(3,r)))) for c in [rng.randrange(r+1) for _ in range(g)]]
        sets,S,blocks,cross,h,d=certificate(r,stars)
        R=reach(sets)
        rho,_=max_spaces(sets)
        assert len(S)==rho
        assert min((h^y).bit_count() for y in R)==d
        for y in R:
            assert (h^y).bit_count()+len(cross)>=len(blocks)
            comparisons+=1
        nonfull+=len(S)<g; nonzero_cross+=bool(cross)
    print(f'PASS: 1000 terminal-closure tight partition certificates; {comparisons} reachable-vector lower-bound comparisons; {nonfull} deficient transversals; {nonzero_cross} nonempty crossing sets; seed=20261205')
