"""Finite exact checks supporting the new proofs (not a formal proof)."""
from itertools import combinations, product
from random import Random
from fractions import Fraction
from collections import Counter

rng = Random(20261128)

def rank(xs):
    basis = {}
    for x in xs:
        while x:
            i=x.bit_length()-1
            if i in basis: x ^= basis[i]
            else:
                basis[i]=x
                break
    return len(basis)

def span(xs):
    s={0}
    for x in xs: s|={a^x for a in s}
    return s

def dot(a,b): return (a&b).bit_count()&1

# Directional-rank identity, including actual coordinate fundamental relations.
spaces = {frozenset({0})}
for k in range(1,5):
    for g in combinations(range(1,16),k): spaces.add(frozenset(span(g)))
sp=sorted(spaces,key=lambda u:(len(u),tuple(sorted(u))))
assert len(sp)==67
n=0
for U in sp:
    I=[]; restrictions=[]
    for j in range(4):
        a=sum(dot(1<<j,u)<<i for i,u in enumerate(sorted(U)))
        if rank(restrictions+[a])>len(restrictions): I.append(j);restrictions.append(a)
    gs=[]
    for j in range(4):
        if j in I: continue
        candidates=[(1<<j)^sum((1<<b) for b,bit in zip(I,t) if bit) for t in product((0,1),repeat=len(I))]
        gs.append(next(g for g in candidates if all(not dot(g,u) for u in U)))
    assert span(gs)=={a for a in range(16) if all(not dot(a,u) for u in U)}
    for K in sp:
        rs=[sum(dot(g,u)<<i for i,u in enumerate(sorted(K))) for g in gs]
        assert rank(rs)==len(K).bit_length()-len(K&U).bit_length()
        n+=1
print('Directional rank identities:',n)

# Greedy bounded-core lemma: calculate exact best XOR excess on small random families.
for _ in range(500):
    r=rng.randint(1,10); sets=[rng.randrange(1<<r) for _ in range(rng.randint(1,9))]
    a=0
    for j in range(1<<len(sets)):
        v=0
        for i,s in enumerate(sets):
            if j>>i&1: v^=s
        a=max(a,v.bit_count()-j.bit_count())
    covered=0; count=0
    for s in sets:
        if (s&~covered).bit_count()>=2: covered|=s; count+=1
    assert count<=2*a and covered.bit_count()<=2*a*(a+1)
    assert all((s&~covered).bit_count()<=1 for s in sets)
print('Greedy XOR core checks: 500')

# Swap graph rank bound (origin labels distinct, no self loops).
for _ in range(4000):
    n=rng.randint(2,18); origins=rng.sample(range(n),rng.randint(1,n));edges=[]
    for i in origins:
        j=rng.choice([j for j in range(n+1) if j!=i]); edges.append((1<<i)^((1<<j) if j<n else 0))
    assert 2*rank(edges)>=len(origins)
print('Distinct-origin swap rank checks: 4000')

# Linear restrictions lose at most the imposed codimension.
for _ in range(500):
    r=rng.randint(1,9); E=list(range(1<<r));maps=[rng.randrange(1<<r) for i in range(rng.randint(0,r))]; kill=[rng.randrange(1<<r) for i in range(rng.randint(0,r))]
    sub=[x for x in E if all(not dot(x,k) for k in kill)]
    image=lambda x:sum(dot(x,m)<<i for i,m in enumerate(maps))
    assert rank(map(image,sub))>=rank(maps)-rank(kill)
print('Restricted-rank checks: 500')

# All sign identities for ordered dyadic amplitudes.
count=0
for x,y,z in product(range(7),repeat=3):
    if not x>=y>=z: continue
    a,b,c=2**x,2**y,2**z
    for signs in product((-1,1),repeat=3):
        vals=[q*s for q,s in zip((a,b,c),signs)]
        D=sum((-1)**(3-i)*abs(sum(J)) for i in range(4) for J in combinations(vals,i))
        expected=2*c*int(signs[1]!=signs[2] if a>b else len(set(signs))>1)
        assert D==expected,(vals,D,expected);count+=1
print('Exact dyadic triple sign checks:',count)

# Relative sign proportions on all affine subspaces of F_2^2.
spaces={frozenset({0}),frozenset(range(4))}|{frozenset({0,i}) for i in range(1,4)}
cosets={frozenset(a^x for x in U) for U in spaces for a in range(4)}
for coset in cosets:
    p=Fraction(len(coset)-int(0 in coset),len(coset))
    assert p in (0,Fraction(1,2),Fraction(3,4),1)
    if p==Fraction(3,4): assert coset==frozenset(range(4))
print('Relative phase cosets:',len(cosets))

# Marker maps: list coordinate labels for each cube, with 0 meaning a fixed zero.
# Independent bit labels local to a cube need not agree with labels in other cubes.
def markers(lam):
    if lam==1: return [[1,1,2,3],[1,1,2,3],[1,2,3,3]],[1,-1,1]
    return [[1,1,2,3,4,5],[1,2,3,3,4,5],[1,2,3,4,5,5]],[1,1,1]

def cube(words,sgn):
    k=max(words); result={}
    for a in range(1<<k):
        x=sum(((a>>(j-1))&1)<<i for i,j in enumerate(words) if j)
        result[x]=sgn*(-1 if a.bit_count()&1 else 1)
    return result

def construction(h, a,b,c,d,lam):
    words, signs=markers(lam); pair=[(0,1),(0,2),(1,2)]; marks=[cube(w,s) for w,s in zip(words,signs)]
    target=(h-a-1,h-b,h-c,h-d-1) if lam==1 else (h-a,h-b,h-c,h-d+1)
    md=[(len(marks[i].keys()&marks[j].keys())).bit_length()-1 for i,j in pair]
    mtri=len(marks[0].keys()&marks[1].keys()&marks[2].keys()).bit_length()-1
    common=target[3]-mtri; pairbits=[target[i]-md[i]-common for i in range(3)]
    private=[h-max(words[i])-common-sum(pairbits[j] for j,p in enumerate(pair) if i in p) for i in range(3)]
    if min([common]+pairbits+private)<0: return False
    for labels,n in [(range(3),common)]+[(p,n) for p,n in zip(pair,pairbits)]+[((i,),n) for i,n in enumerate(private)]:
        for _ in range(n):
            for i in range(3): words[i].append(max(words[i])+1 if i in labels else 0)
    assert all(max(w)==h for w in words)
    # Every word uses only independent copied bits, so the parity rule proves strength.
    cs=[cube(w,s) for w,s in zip(words,signs)]
    assert [len(cs[i].keys()&cs[j].keys()) for i,j in pair]==[2**k for k in target[:3]]
    assert len(cs[0].keys()&cs[1].keys()&cs[2].keys())==2**target[3]
    z=Counter()
    for C in cs: z.update(C)
    assert sum(z.values())==0
    assert max(map(abs,z.values()))<=(2 if lam==1 else 3)
    expected=3-Fraction(1,2**a)-Fraction(1,2**b)-Fraction(1,2**c)+Fraction(lam,2**d)
    assert Fraction(sum(map(abs,z.values())),2**h)==expected
    return True

n=0
for h in range(6,11):
    for a,b,c,d in combinations(range(1,h+1),4):
        if d>a+b: continue
        for lam in (1,3): n+=construction(h,a,b,c,d,lam)
print('Exact third-band parity cube constructions:',n)

# Count lattice points with distinct ordered exponents and d <= a+b.
for t in (16,32,64,128,256):
    # c between b and d; sum over all valid a,b,d, then count c.
    n=sum(sum(max(0,d-b-1) for d in range(b+2,min(t,a+b)+1)) for b in range(2,t) for a in range(1,b))
    print(f't={t:3d}, one-family lattice count={n:10d}, ratio={n/t**4:.8f}, limit={1/96:.8f}')

# Exhaustively verify signed-binary separation on modest interior parameter regions.
for t in (24,40,64):
    vals={};n=0
    for a,b,c,d in combinations(range(1,t+1),4):
        if min(b-a,c-b,d-c)<5 or d>a+b:continue
        for lam in (1,3):
            val=3*(1<<t)-(1<<(t-a))-(1<<(t-b))-(1<<(t-c))+lam*(1<<(t-d))
            assert val not in vals
            vals[val]=(a,b,c,d,lam);n+=1
    print(f'Separated signed-binary profiles, t={t}: {n}')
print('All finite checks passed.')
