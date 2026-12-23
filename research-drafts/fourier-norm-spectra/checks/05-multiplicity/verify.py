"""Independent finite checks of marker equations, signs, cap, and third-band construction.
Run with Python 3; standard library only. Not a proof of dimension-free results.
"""
from itertools import combinations, product
from collections import Counter
from math import comb
from fractions import Fraction
import random

# Equation x+y=e, using parity union-find, with one extra vertex for a fixed bit.
class UF:
    def __init__(self,n): self.p=list(range(n)); self.q=[0]*n
    def root(self,i):
        if self.p[i]!=i:
            p,q=self.root(self.p[i]); self.q[i]^=q; self.p[i]=p
        return self.p[i],self.q[i]
    def eq(self,i,j,e):
        a,b=self.root(i); c,d=self.root(j)
        if a==c:return b^d==e
        self.p[a]=c; self.q[a]=b^d^e; return True
    def dimension(self): return len({self.root(i)[0] for i in range(len(self.p))})

def marker(m,B):
    n=2*m; edges=[[(i,m+i,0)] for i in range(m)]
    for J in combinations(range(m),B+1):
        path=[J[0]]+list(range(n,n+B))+[J[-1]]; n+=B
        for j,i in enumerate(J):
            w,v=path[j:j+2]; edges[i]+=[(w,v,int(j==B)),(w,n,0)];n+=1
    return n,edges

def consistent(n,edges,I,bits):
    f=UF(n+1)
    return all(f.eq(i,j,e) for l in I for i,j,e in edges[l]) and all(f.eq(i,n,v) for i,v in zip(I,bits))

families=0; patterns=0
for m in range(2,8):
    for B in range(1,5):
        n,edges=marker(m,B); dims=[]
        for i,es in enumerate(edges):
            f=UF(n)
            assert all(f.eq(x,y,e) for x,y,e in es)
            classes=Counter(f.root(j)[0] for j in range(n))
            assert [k for k,v in classes.items() if v%2==0]==[f.root(i)[0]]
            dims.append(f.dimension())
        assert len(set(dims))==1
        for k in range(1,m+1):
            for I in combinations(range(m),k):
                found=False; mixed=False
                for bits in product(range(2),repeat=k):
                    if consistent(n,edges,I,bits):
                        assert max(sum(bits),k-sum(bits))<=B
                        found=True; mixed|=0<sum(bits)<k
                    patterns+=1
                assert found==(k<=2*B)
                if found and k>=2: assert mixed
        families+=1
print(f'{families} marker families, {patterns} fixed-bit feasibility cases; all dimensions, sign classes, cap and intersection claims PASS')

# Directly enumerate signed cubes on small marker spaces, and check the actual Walsh moments.
def cube(n,eqs):
    f=UF(n); assert all(f.eq(x,y,e) for x,y,e in eqs)
    roots=sorted({f.root(j)[0] for j in range(n)}); rootix={r:k for k,r in enumerate(roots)}
    vals={}
    for b in range(1<<len(roots)):
        x=sum((((b>>rootix[r])&1)^e)<<j for j,(r,e) in enumerate(f.root(k) for k in range(n)))
        # Adjust the global parity sign outside the function below.
        vals[x]=(-1)**b.bit_count()
    return vals,len(roots)

def fwht(a):
    step=1
    while step<len(a):
        for start in range(0,len(a),2*step):
            for j in range(start,start+step):
                u,v=a[j],a[j+step];a[j],a[j+step]=u+v,u-v
        step*=2
    return a

actual=0
for m,B in [(2,1),(3,1),(3,2),(4,3)]:
    n,edges=marker(m,B);z=[0]*(1<<n); pos=[0]*(1<<n);neg=[0]*(1<<n)
    for i,es in enumerate(edges):
        vals,h=cube(n,es); c0=next(iter(vals))
        adjustment=vals[c0]*(-1)**(c0.bit_count()+((c0>>i)&1))
        for x,v in vals.items():
            v*=adjustment
            assert v==(-1)**(x.bit_count()+((x>>i)&1)); z[x]+=v
            (pos if v==1 else neg)[x]+=1
    assert max(pos)<=B and max(neg)<=B and max(map(abs,z))<=B
    w=fwht(z.copy()); assert all(a==0 for i,a in enumerate(w) if i.bit_count()<h)
    assert all(a%(1<<h)==0 for a in w)
    actual+=1
print(f'{actual} explicit signed marker sums; exact cap and every Walsh condition PASS')

# Build the two sign-pattern witnesses of the third-band theorem on small groups.
# A cube is a list of fixed/free coordinate equivalences, with a parity sign.
def witness(h,ds,positive):
    # pairs (13),(23),(12) assigned in exponent order; pair 12 has least dimension
    d={(0,2):ds[0],(1,2):ds[1],(0,1):ds[2]}
    k={I:h-1-a for I,a in d.items()}
    if positive:
        n=0; blocks=[[] for _ in range(3)]
        def add(I,size):
            nonlocal n
            assert size>=0
            ids=list(range(n,n+size)); n+=size
            for i in I: blocks[i]+=ids
        c=k[0,1];add(range(3),c)
        for I in [(0,2),(1,2)]:add(I,k[I]-c)
        for i in range(3): add([i],h-len(blocks[i]))
        tables=[]
        for i,bl in enumerate(blocks):
            tables.append({sum(((x>>j)&1)<<u for j,u in enumerate(bl)):(-1)**(x.bit_count()+int(i==2)) for x in range(1<<h)})
    else:
        n=3;blocks=[[] for _ in range(3)];K={I:v-1 for I,v in k.items()};H=h-2
        c=max([0]+[sum(K[I] for I in K if i in I)-H for i in range(3)])
        def add(I,size):
            nonlocal n
            assert size>=0
            ids=list(range(n,n+size));n+=size
            for i in I:blocks[i]+=ids
        add(range(3),c)
        for I in K:add(I,K[I]-c)
        for i in range(3):add([i],H-len(blocks[i]))
        # A--B ratio +, A--C -, B--C +; global signs (+,-,+).
        tables=[]
        for i,bl in enumerate(blocks):
            tab={}
            for u,v in product(range(2),repeat=2):
                marker=[(u,u,v),(u,v,v),(u,v,1-u)][i]
                start=sum(b<<j for j,b in enumerate(marker))
                for x in range(1<<H):
                    a=start+sum(((x>>j)&1)<<q for j,q in enumerate(bl));tab[a]=(-1)**(u+v+x.bit_count()+int(i==1))
            tables.append(tab)
    for I in k:assert len(set(tables[I[0]])&set(tables[I[1]]))==2**k[I]
    z=Counter()
    for tab in tables:z.update(tab)
    assert max(map(abs,z.values()))<=1
    expected=Fraction(3)-2**0*Fraction(1,2**ds[0])-Fraction(1,2**ds[1])+(1 if positive else -1)*Fraction(1,2**ds[2])
    assert Fraction(sum(map(abs,z.values())),2**h)==expected
    # All Walsh moments in the small examples, and reproducibly sampled low orders in larger ones.
    rng=random.Random(1973); samples=[0]+[sum(1<<j for j in rng.sample(range(n),rng.randrange(h))) for _ in range(120)]
    for a in samples: assert sum(v*(-1)**((a&x).bit_count()) for x,v in z.items())==0
    return expected

cases=0
for h in range(5,10):
    for ds in combinations(range(1,h-1),3):
        if ds[-1]>ds[0]+ds[1]: continue
        for positive in (False,True):witness(h,ds,positive);cases+=1
print(f'{cases} explicit third-band witnesses; exact masses, pair dimensions, cap, sampled low Walsh moments PASS')

# Count the signed NAF expressions in the full-dimensional triangle region; no collisions.
for t in [16,32,64]:
    S=set();num=0
    for a,b,c in combinations(range(1,t+1),3):
        if min(b-a,c-b)<2 or c>a+b:continue
        num+=1
        for s in (-1,1):S.add(3*(1<<t)-(1<<(t-a))-(1<<(t-b))+s*(1<<(t-c)))
    assert len(S)==2*num
    print(f't={t}: {len(S)} distinct separated values; ratio to t^3/6 = {6*len(S)/t**3:.6f}')
print('All bounded-multiplicity and third-band checks passed.')
