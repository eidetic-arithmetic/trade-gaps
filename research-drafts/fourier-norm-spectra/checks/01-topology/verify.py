#!/usr/bin/env python3
"""Exact finite checks accompanying the paper. Python 3; NumPy for the Walsh check."""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction
from random import Random
import numpy as np

def marker(kind,u,v):
    return ((u,u,v) if kind=='A' else (u,v,v) if kind=='B' else (u,v,1-u), (-1)**(u+v))
T={k:dict(marker(k,u,v) for u,v in product(range(2),repeat=2)) for k in 'ABC'}
R={}
for x,y in product('ABC',repeat=2):
    meet=set(T[x])&set(T[y]); assert len(meet)==(4 if x==y else 2)
    ratios={T[x][a]*T[y][a] for a in meet}; assert len(ratios)==1
    R[x,y]=ratios.pop(); assert R[x,y]==(-1 if {x,y}=={'A','C'} else 1)
assert not (set(T['A'])&set(T['B'])&set(T['C']))

def gadgets(m):
    pairs=list(combinations(range(m),2)); kinds=[[('A' if i==a else 'B' if i==b else 'C') for a,b in pairs] for i in range(m)]
    ratios={}
    for i,j in pairs:
        count=sum(x!=y for x,y in zip(kinds[i],kinds[j])); assert count==2*m-3
        sign=1
        for x,y in zip(kinds[i],kinds[j]): sign*=R[x,y]
        ratios[i,j]=sign
    for i,j,k in combinations(range(m),3):
        assert sum(len({x,y,z})==3 for x,y,z in zip(kinds[i],kinds[j],kinds[k]))==3
        assert ratios[i,j]*ratios[j,k]*ratios[i,k]==-1
    eps=[1]+[-ratios[0,i] for i in range(1,m)]
    assert all(eps[i]*eps[j]*ratios[i,j]==-1 for i,j in pairs)
    return pairs,kinds,eps
npairs=ntriples=0
for m in range(2,13):
    pairs,_,_=gadgets(m); npairs+=len(pairs); ntriples+=len(list(combinations(range(m),3)))
print(f'Marker gadgets: all 9 ordered type pairs; {npairs} pairs and {ntriples} triples of labels checked.')

def fwht(a):
    a=np.array(a,dtype=np.int64,copy=True); h=1
    while h<len(a):
        b=a.reshape(-1,2*h); x=b[:,:h].copy(); y=b[:,h:].copy()
        b[:,:h]=x+y; b[:,h:]=x-y; h*=2
    return a

def trade(m,h,s):
    pairs,kinds,eps=gadgets(m); P=len(pairs); b=2*P; a=b-(2*m-3)
    private=[h-b-sum(s[k] for k,e in enumerate(pairs) if i in e) for i in range(m)]
    assert min(private)>=0
    v=3*P+sum(s)+sum(private)
    assert v<=23
    z=defaultdict(int); supports=[]
    for i in range(m):
        support={}
        for vals in product(range(2),repeat=h):
            p=0; row=[]; sign=eps[i]*(-1)**sum(vals)
            for kind in kinds[i]:
                bits,_=marker(kind,vals[p],vals[p+1]); p+=2; row.extend(bits)
            for j,e in enumerate(pairs):
                if i in e: row.extend(vals[p:p+s[j]]); p+=s[j]
                else: row.extend([0]*s[j])
            for j,f in enumerate(private):
                if i==j: row.extend(vals[p:p+f]); p+=f
                else: row.extend([0]*f)
            assert len(row)==v and p==h
            mask=sum(x<<k for k,x in enumerate(row)); assert mask not in support
            support[mask]=sign; z[mask]+=sign
        supports.append(support)
    for j,(i,k) in enumerate(pairs):
        meet=set(supports[i])&set(supports[k]); assert len(meet)==2**(a+s[j]); assert all(supports[i][x]==-supports[k][x] for x in meet)
    for i,j,k in combinations(range(m),3): assert not(set(supports[i])&set(supports[j])&set(supports[k]))
    assert max(map(abs,z.values()))<=1
    mass=sum(map(abs,z.values())); assert mass==m*2**h-2*sum(2**(a+j) for j in s)
    arr=np.zeros(2**v,dtype=np.int64)
    for k,x in z.items(): arr[k]=x
    w=fwht(arr); assert np.all(w%2**h==0)
    assert all(int(w[k])==0 for k in range(len(w)) if k.bit_count()<h)
    return v,mass//2,Fraction(mass,2**h)
for h in range(3,7):
    for s in range(h-1): trade(2,h,[s])
v,vol,rho=trade(3,10,[0,1,2]); assert (vol,rho)==(1480,Fraction(185,64))
print(f'All Walsh equations checked on 14 two-cube examples and the three-cube example: {v} coordinates, volume {vol}, normalized {rho}.')

rng=Random(27112026)
def span(vecs):
    S={0}
    for v in vecs: S|={x^v for x in S}
    return S

def kernel(x,c): return (x&c).bit_count()%2==0
checks=0
for it in range(300):
    n=rng.randint(1,7); N=2**n; s=rng.randint(1,7)
    U=[span([rng.randrange(N) for j in range(rng.randrange(n+1))]) for i in range(s)]
    chars=[rng.randrange(N) for i in range(s)]; signs=[rng.choice([-1,1]) for i in range(s)]
    terms=[np.array([signs[i]*(-1 if not kernel(x,chars[i]) else 1)*(N//len(U[i])) if x in U[i] else 0 for x in range(N)],dtype=np.int64) for i in range(s)]
    def norm(arr): return Fraction(int(np.abs(arr).sum()),N)
    D=[[max(len(x),len(y))//len(x&y) for y in U] for x in U]
    for i,j,k in product(range(s),repeat=3): assert D[i][k]<=D[i][j]*D[j][k]
    for i,j in combinations(range(s),2): assert Fraction(int(np.minimum(np.abs(terms[i]),np.abs(terms[j])).sum()),N)==Fraction(1,D[i][j])
    labels=[rng.randrange(3) for i in range(s)]
    allsum=sum(terms); assert np.all(fwht(allsum)%N==0)
    clusters=[[i for i in range(s) if labels[i]==c] for c in set(labels)]
    parts=[sum(terms[i] for i in I) for I in clusters]
    delta=sum(norm(a) for a in parts)-norm(allsum)
    bound=2*sum(Fraction(1,D[i][j]) for i,j in combinations(range(s),2) if labels[i]!=labels[j]); assert 0<=delta<=bound
    for I,A in zip(clusters,parts):
        k0=set.intersection(*(U[i] for i in I)); k0={x for x in k0 if all(kernel(x,chars[i]) for i in I)}
        S=span(set.union(*(U[i] for i in I))); left=set(S); vals=[]
        while left:
            x=min(left); coset={x^y for y in k0}; left-=coset
            assert len({int(A[y]) for y in coset})==1
            vals.append(sum(int(A[y]) for y in coset))
        assert Fraction(sum(map(abs,vals)),N)==norm(A)
        r=max(D[i][j].bit_length()-1 for i,j in product(I,repeat=2)); beta=(len(I)-1)*r+len(I)
        assert len(S)//len(k0)<=2**(len(I)*beta)
        assert (norm(A)*2**beta).denominator==1
        checks+=1
print(f'300 random exact binary coset decompositions; {checks} cluster quotients, overlap and cancellation bounds checked.')
print('All checks passed. These finite checks do not prove the dimension-free spectrum theorem or certify historical priority.')
