"""Independent determinant oracle by permutations, no elimination."""
from itertools import permutations,product
from math import prod
from regression import coeffs
def ids(s):return [i for i in range(s.bit_length()) if s>>i&1]
def det(C,R,S):
    assert R.bit_count()==S.bit_count()
    return sum(prod(C[i]>>j&1 for i,j in zip(ids(R),p)) for p in permutations(ids(S)))%2
def inv(C,J,D):
    A=[c^(D&(1<<i)) for i,c in enumerate(C)]
    if not det(A,J,J):return None
    return [sum(det(A,J^(1<<k),J^(1<<i))<<k for k in ids(J)) if J>>i&1 else 0 for i in range(len(C))]
def audit():
    count=symmetric=0
    for n in range(4):
        R=range(1<<n)
        for C in product(R,repeat=n):
            sym=all((C[i]>>j^C[j]>>i)&1==0 for i in range(n) for j in range(n))
            diag=sum((c&(1<<i)) for i,c in enumerate(C))
            sels=[]
            for J in R:
                for D in R:
                    if D&~J: continue
                    M=inv(C,J,D)
                    if M is None:continue
                    minors={(I,K):det(M,I,K) for I in R for K in R if I.bit_count()==K.bit_count()}
                    sels.append((J,D,M,minors))
            for ell in R:
                cs=[coeffs(C,ell,T) for T in R]
                for J,D,M,minors in sels:
                    x=sum((((D^ell)&m).bit_count()%2)<<i for i,m in enumerate(M))
                    assert all(((C[i]&x).bit_count()^(ell>>i))&1==0 for i in ids(x))
                    if sym:
                        assert all(((m>>i)^((ell^diag)&m).bit_count()^(x>>i))&1==0 for i,m in enumerate(M))
                        symmetric+=1
                    for T in R:
                        assert sum(minors[key] for key in cs[T])%2==(x&T==T)
                        count+=1
    print('Completed selector comparisons',count,'symmetric vector checks',symmetric)
if __name__=='__main__':audit()
