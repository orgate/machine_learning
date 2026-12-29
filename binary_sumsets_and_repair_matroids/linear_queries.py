"""Construct deepest targets and period bases with deterministic linear/partition
matroid augmentation, without enumerating assignments or forests.
Input stars: (center, neighbors), root 0, nonroot vertices 1..r.
"""
from collections import deque
from random import Random


def coord(v): return 0 if v == 0 else 1 << (v-1)

def project(w,x): return x^w if w and x & (1 << (w.bit_length()-1)) else x

def coefficients(reps):
    """Return a coordinate decoder for an independent list of binary vectors."""
    basis={}
    for i,x in enumerate(reps):
        mask=1<<i
        while x:
            p=x.bit_length()-1
            if p not in basis:
                basis[p]=(x,mask); break
            v,m=basis[p]; x^=v; mask^=m
        else: raise ValueError('dependent representatives')
    def decode(x):
        mask=0
        while x:
            p=x.bit_length()-1
            if p not in basis: return None
            v,m=basis[p]; x^=v; mask^=m
        return mask
    return decode


def max_transversal(sets):
    """One independent nonzero representative per selected gate; maximum size.
    BFS replacement paths preserve the previous span and add one direction.
    """
    selected={}
    while True:
        used=sorted(selected)
        decode=coefficients([selected[i] for i in used])
        roots=[i for i in range(len(sets)) if i not in selected]
        parent={i:None for i in roots}
        todo=deque(roots)
        end=None
        while todo and end is None:
            i=todo.popleft()
            for x in sets[i]:
                if not x: continue
                mask=decode(x)
                if mask is None:
                    end=(i,x); break
                for k,j in enumerate(used):
                    if mask>>k&1 and j not in parent:
                        parent[j]=(i,x);todo.append(j)
        if end is None: return selected
        i,x=end
        selected[i]=x
        while parent[i] is not None:
            i,x=parent[i]
            selected[i]=x
        # Development assertion checks independence, not a search over choices.
        coefficients(list(selected.values()))


def solve(r, rows, rhs):
    """Solve row dot x = rhs over F2. Return one solution and kernel basis."""
    b={}
    for v,t in zip(rows,rhs):
        while v:
            p=v.bit_length()-1
            if p not in b:
                b[p]=(v,t);break
            w,z=b[p]; v^=w;t^=z
        else:
            if t: raise ValueError('inconsistent system')
    def extend(x,hom):
        for p,(v,t) in sorted(b.items()):
            if ((v&x).bit_count()&1) != (0 if hom else t): x^=1<<p
        return x
    return extend(0,False),[extend(1<<p,True) for p in range(r) if p not in b]


def forest_blocks(r, edges):
    parent=list(range(r+1))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for x in edges:
        endpoints=[i+1 for i in range(r) if x>>i&1]
        if len(endpoints)==1: endpoints.insert(0,0)
        assert len(endpoints)==2
        a,b=map(root,endpoints);assert a!=b;parent[a]=b
    blocks={}
    for v in range(1,r+1):
        k=root(v)
        if k!=root(0): blocks[k]=blocks.get(k,0)|coord(v)
    return sorted(blocks.values())


def deepest_and_periods(r,stars):
    sets=[sorted({0}|{coord(c)^coord(v) for v in ns}) for c,ns in stars]
    rho=len(max_transversal(sets));d=r-rho
    normals=[];known=[];queries=0
    while True:
        _,null=solve(r,normals,[0]*len(normals))
        for w in null:
            if coefficients(known)(w) is not None: continue
            qs=[sorted({project(w,x) for x in S}) for S in sets]
            selected=max_transversal(qs);queries+=1
            if len(selected)<rho:
                known.append(w)
                continue
            # Lift one projected representative in each selected class.
            edges=[next(x for x in sets[i] if project(w,x)==y) for i,y in selected.items()]
            blocks=forest_blocks(r,edges)
            assert len(blocks)==d
            n=next(n for n in blocks if (n&w).bit_count()%2)
            normals.append(n)
            break
        else:
            h,L=solve(r,normals,[1]*len(normals))
            assert queries==r and len(L)==len(known)
            return {'rank':rho,'defect':d,'target':h,'period_basis':L,'normal_basis':normals,'queries':queries}


if __name__=='__main__':
    # Compare the constructive algorithm against exhaustive sumset distance and period tests.
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent/"graphic/checks"))
    from deepest_holes import reach,span,max_spaces
    rng=Random(20261203+1); queries=0; nontrivial=0
    for _ in range(600):
        r=rng.randint(1,7);g=rng.randint(0,7)
        stars=[(c, rng.sample([v for v in range(r+1) if v!=c],rng.randint(1,min(r,3))))
               for c in [rng.randrange(r+1) for _ in range(g)]]
        sets=[[0]+[coord(c)^coord(v) for v in ns] for c,ns in stars]
        R=reach(sets);U=set(range(1<<r)); ans=deepest_and_periods(r,stars)
        rho,_=max_spaces(sets)
        assert rho==ans['rank']
        ds={x:min((x^y).bit_count() for y in R) for x in U}
        H={x for x in U if ds[x]==max(ds.values())}
        L={w for w in U if {x^w for x in R}==R}
        assert max(ds.values())==ans['defect']
        assert span(ans['period_basis'])==L
        assert H=={ans['target']^w for w in L}
        T=[i for i,S in enumerate(sets) if len(max_transversal(sets+[S]))==rho]
        assert span([v for i in T for v in sets[i]])==L
        queries+=ans['queries'];nontrivial+=bool(ans['period_basis'])
    print(f'PASS: 600 constructive deepest-hole/period comparisons; {queries} projected-rank queries; {nontrivial} nontrivial period groups; seed=20261204')
    stars=[(0,[1]),(0,[1]),(0,[2,3])]
    print('Worked example r=4:',deepest_and_periods(4,stars))
