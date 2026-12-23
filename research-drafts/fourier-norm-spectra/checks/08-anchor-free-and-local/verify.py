from fractions import Fraction
from itertools import combinations,product
from math import comb
from random import Random
from odd_parts import subspaces,odd,diff

count=0
for j in range(2,8):
    D=[diff(j,k) for k in range(j+1)]
    assert D==[0]+[2*(-1)**(j-1)*comb(j-2,k-1) for k in range(1,j)]+[0]
    assert sum(D[s.bit_count()] for s in range(1<<(j-1)))==(-1)**(j-1)*comb(2*j-2,j-1)
    B=comb(2*j-2,j-1)//2
    c=odd(sum(D[s.bit_count()] for s in range(1<<(j-1))))
    if j>2:assert abs(c)>comb(2*j-4,j-2)//2
    mx=0; n=0
    for S in subspaces(j-1):
        p=odd(sum(D[s.bit_count()] for s in S))
        assert abs(p)<=B
        mx=max(mx,abs(p));n+=1
    count+=n
    print(f'size {j}: {n} affine relative-sign spaces; max odd part {mx}; bound {B}; independent {c}')
print(f'Coefficient rigidity: {count} affine sign spaces checked')

# Exact weighted interaction expectation from the finite subset/sign sum.
def mixed_average(w):
    n=len(w);total=Fraction(0)
    for mask in range(1<<n):
        a=[w[i] for i in range(n) if mask>>i&1]
        total+=(-1)**(n-len(a))*Fraction(sum(abs(sum(s*v for s,v in zip(sg,a))) for sg in product((-1,1),repeat=len(a))),1<<len(a))
    return total
rng=Random(20261128)
ct=0
for j in range(2,8):
    for w in [tuple(rng.randrange(1,21) for _ in range(j)) for _ in range(120)]+[(1,)*j,tuple(2**i for i in range(j))]:
        c=mixed_average(w)
        assert (-1)**(j-1)*c>0
        ct+=1
print(f'Weighted mixed differences: {ct} exact positive-weight tests')

# Seven-label incidence and perturbations: rank of the normal vectors
# and algebraic zeta-block construction, without allocating huge spaces.
def rank(vs):
    piv={}
    for v in vs:
        while v:
            j=v.bit_length()-1
            if j in piv:v^=piv[j]
            else:piv[j]=v;break
    return len(piv)
sets=[i for i in range(1,128) if i.bit_count()>=2]
r={i:rank([k+1 for k in range(7) if i>>k&1]) for i in sets}
assert sum(i.bit_count()==3 and r[i]==2 for i in sets)==7
lines=[i for i in sets if i.bit_count()==3 and r[i]==2]
assert all(sum((a&i)==a for i in lines)==1 for a in sets if a.bit_count()==2)
assert all(r[i]==3 for i in sets if i.bit_count()>=4)
# All label permutations preserve unique low triple reconstruction.
for perm in __import__('itertools').permutations(range(7)):
    ls=[sum(1<<perm[j] for j in range(7) if i>>j&1) for i in lines]
    assert len({a for a in sets if a.bit_count()==2 and any(a&i==a for i in ls)})==21
print('Fano core: all 5040 label permutations recover 21 pairs from seven triples')

# Scale assignment and inverse subset zeta transform. n is symbolic in
# the geometry; here choose large integers so the perturbation box is nonempty.
for m in (7,8,9):
    fam=[i for i in range(1,1<<m) if i.bit_count()>=2]
    q=len(fam); n=10**12*q; b=n//(10**9*q); H=q*b
    s={a:rng.randrange(b+1) for a in fam}; R=100*m+100
    v=list(range(1,8))+[1]*(m-7)
    base={i:n*(rank([v[j] for j in range(m) if i>>j&1])-1+sum(R**(j+1) for j in range(7,m) if i>>j&1)) for i in fam}
    d={i:base[i]+H-sum(s[a] for a in fam if a&i==i) for i in fam}
    got={}
    for i in sorted(fam,key=int.bit_count,reverse=True):
        got[i]=base[i]+H-d[i]-sum(got[a] for a in got if a&i==i)
    assert got==s
    for k in range(7,m):
        U=n*(3+sum(R**j for j in range(8,k+1)))
        low=[i for i in fam if d[i]<=U]
        assert len(low)==2**k-k-1 and all(i<(1<<k) for i in low)
        assert all(d[i]>m*U for i in fam if i not in low)
    print(f'Full family m={m}: {q} invertible parameters; hierarchical gap checks passed')
