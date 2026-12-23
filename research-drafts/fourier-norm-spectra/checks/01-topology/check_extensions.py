#!/usr/bin/env python3
"""Independent finite consistency checks for the revised results; not proof certification.
Only the standard library is needed. Exact arithmetic for N=2,3,4,6.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd,lcm,isqrt
from random import Random
rng=Random(28112026)

def vectors(N,n): return list(product(range(N),repeat=n))
def add(x,y,N): return tuple((a+b)%N for a,b in zip(x,y))
def span(gens,N,n):
    S={(0,)*n}
    for g in gens:
        S={tuple((x[j]+a*g[j])%N for j in range(n)) for x in S for a in range(N)}
    return S

def cyclo(N,k):
    k%=N
    if N==2: return ((1 if k==0 else -1),)
    return {3:((1,0),(0,1),(-1,-1)),4:((1,0),(0,1),(-1,0),(0,-1)),6:((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))}[N][k]
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,c): return tuple(c*x for x in a)
def zero(N): return tuple(F(0) for _ in cyclo(N,0))
def phase(N,x,c,eps=1): return scale(cyclo(N,sum(a*b for a,b in zip(x,c))),eps)
def mag2(N,a):
    if N==2: return a[0]**2
    x,y=a
    return x*x+y*y+({3:-1,4:0,6:1}[N])*x*y

def squarefree(n):
    # return (largest square factor's square root, square-free part)
    if n==0: return 0,1
    k,r,p=1,1,2
    while p*p<=n:
        a=0
        while n%p==0: n//=p; a+=1
        k*=p**(a//2); r*=p**(a%2); p+=1
    return k,r*n

def radical_add(out,q,sign=1):
    if q==0: return
    a,b=squarefree(q.numerator*q.denominator)
    out[b]+=sign*F(a,q.denominator)

def norm(N,mu):
    out=defaultdict(F)
    for a in mu.values(): radical_add(out,mag2(N,a))
    return {k:v for k,v in out.items() if v}

def values(N,n,terms):
    mu=defaultdict(lambda:zero(N))
    for U,c,e in terms:
        for x in U: mu[x]=plus(mu[x],scale(phase(N,x,c,e),F(1,len(U))))
    return {x:a for x,a in mu.items() if any(a)}

def denom(mu):
    return lcm(1,*(a.denominator for v in mu.values() for a in v))

def prune(N,n,terms,D):
    L=len(terms); B=L*L+1
    j=next(j for j in range(L+1) if not any(D*B**j<len(U)<=D*B**(j+1) for U,c,e in terms))
    small=[t for t in terms if len(t[0])<=D*B**j]
    large=[t for t in terms if len(t[0])>D*B**(j+1)]
    assert len(small)+len(large)==len(terms)
    assert not values(N,n,large)
    assert values(N,n,small)==values(N,n,terms)
    return len(large)

def region_expression(N,n,terms):
    # Build actual phase partition, then independently expand region counts by inclusion-exclusion.
    states=set()
    for x in vectors(N,n):
        state=tuple(sum(a*b for a,b in zip(x,c))%N if x in U else -1 for U,c,e in terms)
        if any(s>=0 for s in state): states.add(state)
    out=defaultdict(F)
    for state in states:
        active=[i for i,s in enumerate(state) if s>=0]
        inactive=[i for i,s in enumerate(state) if s<0]
        A=set.intersection(*(set(x for x in terms[i][0] if sum(a*b for a,b in zip(x,terms[i][1]))%N==state[i]) for i in active))
        for k in range(len(inactive)+1):
            for J in combinations(inactive,k):
                C=A.intersection(*(terms[j][0] for j in J))
                if not C: continue
                z=zero(N)
                for i in active:
                    U,c,e=terms[i]
                    assert len(U)%len(C)==0
                    z=plus(z,scale(cyclo(N,state[i]),F(e*len(C),len(U))))
                radical_add(out,mag2(N,z),(-1)**k)
    return {k:v for k,v in out.items() if v}

random_count=0
for N in (2,3,4,6):
    for _ in range(35):
        n=rng.randint(1,3); allx=vectors(N,n); L=rng.randint(1,5)
        terms=[(span([rng.choice(allx) for _ in range(rng.randint(0,n))],N,n),rng.choice(allx),rng.choice((-1,1))) for _ in range(L)]
        mu=values(N,n,terms)
        assert norm(N,mu)==region_expression(N,n,terms)
        prune(N,n,terms,denom(mu)); random_count+=1
print(f'{random_count} exact cyclotomic phase-region expansions and denominator-pruning comparisons (N=2,3,4,6).')

# A nontrivial identity involving different supporting subgroups: sum of p character-Haar
# terms on V equals Haar on the kernel of the quotient character. The entire large part must disappear.
for N,p,n in [(2,2,8),(3,3,5),(4,2,5),(6,2,4)]:
    V=set(vectors(N,n)); W={x for x in V if x[0]%p==0}; o=(0,)*n
    terms=[({o},o,1)]+[(V,(k*(N//p),)+(0,)*(n-1),1) for k in range(p)]+[(W,o,-1)]
    assert values(N,n,terms)=={o:scale(cyclo(N,0),F(1))}
    assert prune(N,n,terms,1)==p+1
print('Four nontrivial large-support cancellation identities checked, including composite exponent.')

# The sharp lower constructions at integer norms, using independent coordinate Haar measures.
# This checks norm and affine directions analytically by exact enumeration on the union, not full product.
for N in (2,3,4,6):
    for h in (2,3):
        for m in (1,2,3,4):
            d=h*m; o=(0,)*d; terms=[]
            for i in range(m):
                U={ (0,)*(i*h)+x+(0,)*((m-i-1)*h) for x in vectors(N,h)}
                terms.append((U,o,1))
            mu=values(N,d,terms)
            assert denom(mu)<=N**h and (N**h)%denom(mu)==0
            assert norm(N,mu)=={1:F(m)}
            assert o in mu
            for j in range(d): assert tuple(1 if k==j else 0 for k in range(d)) in mu
print('32 exact integer-norm realizations: full affine direction group C_N^(mh).')

# Trade overlap: a 3/2-normalized strength-one simple trade and a minimum trade.
def cube(n,coords,eps=1):
    return {sum(v<<c for v,c in zip(b,coords)):eps*(-1)**sum(b) for b in product((0,1),repeat=len(coords))}
def combine(*zs):
    out=defaultdict(int)
    for z in zs:
        for x,c in z.items(): out[x]+=c
    return {x:c for x,c in out.items() if c}
def pad(z,n,j):
    return {x|(s<<n):c*(-1)**s.bit_count() for x,c in z.items() for s in range(2**j)}
def check_trade(z,n,t):
    assert all(abs(c)==1 for c in z.values())
    for k in range(t+1):
        for J in combinations(range(n),k):
            mask=sum(1<<x for x in J)
            assert sum(c for x,c in z.items() if x&mask==mask)==0
    return F(sum(map(abs,z.values())),2**(t+1))
a=combine(cube(4,[0,1]),cube(4,[2,3],-1))
# translate a to contain zero (since zero was canceled) and fix sign
origin=next(iter(a)); a={x^origin:c*a[origin] for x,c in a.items()}
b=cube(2,[0,1],-1)
assert a[0]==1 and b[0]==-1 and check_trade(a,4,1)==F(3,2)
for j in range(4):
    aa=pad(a,4,j); bb=pad(b,2,j); n=6+2*j
    zz=combine(aa,{x<<(4+j):c for x,c in bb.items()})
    assert check_trade(zz,n,1+j)==F(5,2)-F(1,2**(1+j))
print('Four arbitrary-trade overlap lifts verified by exact incidence equations.')
print('All extension checks passed. General claims depend on the written proofs.')
