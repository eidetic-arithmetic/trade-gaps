#!/usr/bin/env python3
"""Exact finite checks for Sections 38--39 (not a proof of the general results)."""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb
from random import Random

rng = Random(20261128)

def pop(x): return x.bit_count()
def subs(m, min_size=2): return [i for i in range(1,1<<m) if pop(i)>=min_size]
def sub(a,b): return a & b == a

def rank(vs):
    basis={}
    for v in vs:
        while v:
            k=v.bit_length()-1
            if k not in basis:
                basis[k]=v;break
            v ^= basis[k]
    return len(basis)

def basis(vs):
    b={}
    for v in vs:
        w=v
        while w:
            k=w.bit_length()-1
            if k not in b:
                b[k]=w;yield v;break
            w^=b[k]

def span(vs):
    s={0}
    for v in vs:s |= {x^v for x in s}
    return s

# Independent signs: check formula by direct averaging for each subset size.
for j in range(1,17):
    a=[sum(F(comb(k,l)*abs(k-2*l),2**k) for l in range(k+1)) for k in range(j+1)]
    c=sum((-1)**(j-k)*comb(j,k)*a[k] for k in range(j+1))
    assert c == F((-1)**(j-1)*comb(2*j-2,j-1),2**(j-1)) and c!=0
print('16 exact independent-sign mixed-difference identities passed.')

# All valid assignments for the hierarchical labeling test at m=3,4.
# The rank function on the three high positions is just a small bounded perturbation.
# Enumerate every monotone bijection in increasing numerical order, pruning as soon
# as an overlap-subadditivity inequality can be checked.
for m in (3,4,5):
    S=subs(m); full=(1<<m)-1; w=[(100*m+100)**(i+1) for i in range(m)]
    vals={I:sum(w[i] for i in range(m) if I>>i&1)+pop(I)%4 for I in S}
    nums=sorted(vals.values())
    assigned={1<<i:0 for i in range(m)}
    # Need not enumerate permutations of all 26 interactions at m=5. Instead
    # independently enumerate admissible nested pair graphs; then sample legal
    # label permutations and verify decoder. Full assignment census only m<=4.
    if m>4: continue
    constraints=[(I,J,I|J) for I in S for J in S if I&J and (I|J)!=I and (I|J)!=J]
    checks={I:[(a,b,c) for a,b,c in constraints if I in (a,b,c)] for I in S}
    ans=0
    def rec(k):
        global ans
        if k==len(S):
            # recover nested chain by threshold and use union of the first two.
            old=set()
            lab={}
            for l in range(2,m+1):
                u=sum(w[:l])+4
                verts={i for i in range(m) if any(assigned[(1<<i)|(1<<j)]<=u for j in range(m) if j!=i)}
                assert len(verts)==l and old <= verts
                if l==2:
                    for q,i in enumerate(sorted(verts)):lab[q]=i
                else:lab[l-1]=next(iter(verts-old))
                old=verts
            for I in S:
                if I&3 == 3 or I&3==0:
                    B=sum(1<<lab[i] for i in range(m) if I>>i&1)
                    assert assigned[B]==vals[I],(m,I,B,assigned[B],vals[I])
            ans+=1;return
        v=nums[k]
        for I in S:
            if I in assigned:continue
            if any(J not in assigned for J in S if J!=I and sub(J,I)):continue
            assigned[I]=v
            ok=True
            for a,b,c in checks[I]:
                if a in assigned and b in assigned:
                    if c in assigned and assigned[c]>assigned[a]+assigned[b]:ok=False;break
                    if c not in assigned and k+1<len(nums) and nums[k+1]>assigned[a]+assigned[b]:ok=False;break
            if ok:rec(k+1)
            del assigned[I]
    rec(0)
    print(f'm={m}: all {ans} monotone, overlap-subadditive tagged assignments passed the hierarchical label test.')

# Base Fano profile using explicit GF(2) spans, n=1,2; direct verification
# of the anchored rank and all subset dimensions before large padding.
for n in (1,2):
    M=9; H=3*n
    planes=[]
    for a in range(8):
        if a==0: planes.append(set(range(1<<H)));continue
        def ok(x):
            s=0
            for j in range(3):
                if a>>j&1:s ^= (x>>(j*n))&((1<<n)-1)
            return s==0
        planes.append({x for x in range(1<<H) if ok(x)})
    vs=[0,0]+list(range(1,8))
    for I in subs(M):
        v=[vs[i] for i in range(M) if I>>i&1]
        pts=set.intersection(*(planes[x] for x in v))
        assert len(pts)==2**(n*(3-rank(v)))
    print(f'Fano n={n}: all {len(subs(M))} nonsingleton intersections verified.')

# Zeta maps used to tag independently and neutral lattice padding: check
# unit-triangular inversion for every m through 9.
for m in range(2,10):
    S=sorted(subs(m),key=lambda x:(-pop(x),x)); data={I:rng.randrange(100) for I in S}
    z={I:sum(data[A] for A in S if sub(I,A)) for I in S}; r={}
    for I in S:r[I]=z[I]-sum(v for A,v in r.items() if sub(I,A))
    assert r==data
print('8 full subset-zeta integer inversions passed (through 502 interactions).')

# Relative sign signatures and common-coordinate compression, using actual
# indicator directions. Each group is a nonzero bit mask; groups in a cube
# have disjoint supports. All computations use exact binary span sets.
def profiles(gs, v):
    m=len(gs); spaces=[]; signs=[]
    for g in gs:
        table={0:0}
        for a in g:table |= {x^a:p^1 for x,p in list(table.items())}
        spaces.append(set(table)); signs.append(table)
    d={}; rel={}
    for I in subs(m):
        ls=[i for i in range(m) if I>>i&1]; J=set.intersection(*(spaces[i] for i in ls));
        d[I]=len(gs[0])-(len(J).bit_length()-1)
        rel[I]=frozenset(sum((signs[i][x]^signs[ls[0]][x])<<k for k,i in enumerate(ls[1:])) for x in J)
    return d,rel,spaces,signs

def compress(gs,v):
    m=len(gs); d,rel,spaces,signs=profiles(gs,v)
    # Common indicator vectors are the minimal nonzero support sets.
    W=set.intersection(*spaces); inds=[]
    for a in sorted(W-{0},key=lambda a:(pop(a),a)):
        if not any((b&a)==b for b in inds):inds.append(a)
    assert span(inds)==W and sum(pop(x) for x in inds)==pop(sum(inds))
    image=lambda a:sum((signs[i][a]^signs[0][a])<<(i-1) for i in range(1,m))
    keep=[]
    for a in inds:
        if rank([image(x) for x in keep]+[image(a)])>len(keep):keep.append(a)
    if not keep and inds and len(gs[0])==len(inds):keep.append(inds[0])
    cut=sum(a&-a for a in inds if a not in keep)
    new=[[a for a in g if not a&cut] for g in gs]
    nd,nr,_,_=profiles(new,v)
    assert d==nd and rel==nr and len(new[0])<=d[(1<<m)-1]+m
    return len(inds)-len(keep)

cases=0; dropped=0
for _ in range(600):
    m=rng.randint(2,5); v=rng.randint(5,9); h=rng.randint(1,min(4,v-1)); common=rng.randrange(3)
    v0=v-common
    if v0<h:continue
    groups=[]
    for i in range(m):
        g=[1<<j for j in range(h)]
        # Randomized copy groups; random permutation of coordinates
        for j in range(h,v0):
            k=rng.randrange(h+1)
            if k<h:g[k]|=1<<j
        p=list(range(v0));rng.shuffle(p)
        g=[sum(1<<p[j] for j in range(v0) if a>>j&1) for a in g]
        g += [1<<j for j in range(v0,v)]
        groups.append(g)
    dropped+=compress(groups,v);cases+=1
print(f'{cases} common-direction compression checks passed; {dropped} common indicator directions removed.')

# Finite signature gadget: explicitly compute the relative images for every
# I and every nonzero relative sign vector on I, with m=2..5.
cases=0
for m in range(2,6):
    for I in subs(m):
        ls=[i for i in range(m) if I>>i&1]
        for sig in range(1,1<<(len(ls)-1)):
            bits={i:(sig>>(k-1)&1 if k else 0) for k,i in enumerate(ls)}
            g=[[1,2] if bits[i]==0 else [3] for i in ls]
            gs=[[] for _ in range(m)]
            for i,gr in zip(ls,g):gs[i]=gr
            # Add private bits so dimensions all equal to 2.
            for i in range(m):gs[i]+=[1<<(2+2*i+j) for j in range(2-len(gs[i]))]
            _,r,_,_=profiles(gs,2+2*m)
            for J in subs(m):
                js=[i for i in range(m) if J>>i&1]
                e=0 if not sub(J,I) else sum((bits[i]^bits[js[0]])<<k for k,i in enumerate(js[1:]))
                assert r[J]==frozenset((0,e))
            cases+=1
print(f'{cases} exact two-bit relative-sign gadgets passed all intersection tests.')
