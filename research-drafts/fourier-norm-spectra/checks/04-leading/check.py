"""Independent finite checks for the first-accumulation paper.
Rational jet calculations and ternary enumeration are exact; numerical phase
separation tests are diagnostic checks, not proofs of the infinite assertions.
"""
from fractions import Fraction as Q
from collections import defaultdict, Counter
from math import isqrt, comb, factorial, prod, log
from itertools import product
import mpmath as mp

mp.mp.dps=160

def fac(n):
    r={};p=2
    while p*p<=n:
        while n%p==0:r[p]=r.get(p,0)+1;n//=p
        p+=1
    if n>1:r[n]=r.get(n,0)+1
    return r

def phases(N):
    fs=[]
    for ell in range(2,N+1):
        if N%ell:continue
        if ell>=3:fs.append((ell,1))
        if (ell%2 or N%(2*ell)==0):fs.append((ell,-1))
    return fs

def binhalf(n):
    a=Q(1)
    for k in range(n):a*= (Q(1,2)-k)/(k+1)
    return a

def jet(phi,n):
    ell,eps=phi; a=Q(0); deg=n+1
    for i in range(deg+1):
        j=deg-i
        if (i-j)%ell==0:
            a+=binhalf(i)*binhalf(j)*(1 if eps==1 or ((i-j)//ell)%2==0 else -1)
    return a/(2**n if phi==(2,-1) else 1)

def jet_increments(N):
    fs=phases(N); D=max(N-1,3); counts=[]
    for n in range(D+1):
        counts.append(len({tuple(jet(f,i) for i in range(1,n+1)) for f in fs}))
    return {i:counts[i]-(counts[i-1] if i>1 else 0) for i in range(1,D+1) if counts[i]-(counts[i-1] if i>1 else 0)}

def predicted_increments(N):
    groups=Counter(4 if f==(2,-1) else f[0] for f in phases(N)); orders=sorted(groups)
    return {k:v for k,v in {1:1,**{ell-1:groups[ell]-int(ell==orders[-1]) for ell in orders}}.items() if v}

def js(s,n):
    return sum(Q(comb(s-1,k)*(-1)**k*(n+1)**(s-1-k),2*s*factorial(s-1)**2*n**s*(2*s-1-k))*(1-Q(1,(n+1)**(2*s-1-k))) for k in range(s))

print('Exact rational Taylor jets and covering coefficients:')
for N in range(3,41):
    f=fac(N); a=f.get(2,0); div=prod(v+1 for p,v in f.items() if p!=2)
    count=2*(div-1) if a==0 else (2*a+1)*div-3
    assert len(phases(N))==count
    inc=jet_increments(N);assert inc==predicted_increments(N),(N,inc,predicted_increments(N))
    assert sum(inc.values())==count
    J=sum(v*js(len(f),n) for n,v in inc.items())
    if N in (3,4,5,6,8,9,10,12,15,16,18,27,30):print(N, 'phases',count,'increments',inc,'rational metric numerator',J)
print('N=3,...,40: all jet and phase-count checks passed.')

# Numerical cross-check of the full exact prime-power two-term counts.
print('\nPrime-power enumeration of two-term loss families at h=8:')
for p,a in [(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)]:
    N=p**a;h=8
    fs=phases(N); Ls=[]
    for ell,eps in fs:
        e=fac(ell)[p];rot=0 if eps==1 else 1
        roots=[mp.exp(mp.pi*1j*(2*j+rot)/ell) for j in range(ell)]
        for k in range(h-e+1):
            for d in range(k+1):
                z=mp.mpf(p)**(-d)
                av=mp.fsum(abs(1+z*u) for u in roots)/ell
                Ls.append(2-mp.mpf(p)**(-k)*(1-(av-1)/z))
    Ls.extend(2-2*mp.mpf(p)**(-k) for k in range(1,h+1)); Ls.extend(map(mp.mpf,[0,1,2])); Ls.sort()
    distinct=1+sum(abs(x-y)>mp.mpf('1e-130') for x,y in zip(Ls,Ls[1:]))
    if p==2:expected=h+2+sum(comb(h-j+2,2) for j in range(2,a+1))+sum(comb(h-j+2,2) for j in range(1,a))
    else:expected=3+h*(p!=3)+2*sum(comb(h-j+2,2) for j in range(1,a+1))
    assert distinct==expected,(p,a,distinct,expected)
    print(N, distinct)

# Exact radical dictionaries for F_3^2.  A radical is keyed by its squarefree part.
def rad(n):
    if n==0:return 1,0
    a=prod(p**(v//2) for p,v in fac(n).items());return n//(a*a),a

def key(items):
    c=defaultdict(Q)
    for n,q in items:
        b,a=rad(n);c[b]+=a*q
    return tuple(sorted((b,v) for b,v in c.items() if v))

def bounds(k,B=10**12):
    lo=hi=Q(0)
    for b,c in k:
        r=isqrt(b*B*B);l=Q(r,B);u=l if r*r==b*B*B else Q(r+1,B)
        lo+=c*(l if c>=0 else u);hi+=c*(u if c>=0 else l)
    return lo,hi

pts=list(product(range(3),repeat=2)); D=9
W=[[sum(x*y for x,y in zip(a,b))%3 for b in pts]for a in pts]
R=[[int(x==0)-int(x==2) for x in row] for row in W]; I=[[int(x==1)-int(x==2)for x in row]for row in W]
vals={}
for f in product((-1,0,1),repeat=D):
    u=[sum(x*y for x,y in zip(row,f)) for row in R];v=[sum(x*y for x,y in zip(row,f)) for row in I]
    k=key((x*x-x*y+y*y,Q(1,D))for x,y in zip(u,v))
    if k in vals:continue
    lo,hi=bounds(k)
    if hi<=2:vals[k]=f
    else:assert lo>2,(k,lo,hi)
# Since every value <2 in this census is at most 2-1/27, any two-term
# representative has max relative index B=3^k<=54 and hence k<=3.
for k in vals:
    if k!=((1,Q(2)),):assert bounds(k)[1]<=2-Q(1,27)
alltwo={(),((1,Q(1)),),((1,Q(2)),)}
for k in range(1,4):alltwo.add(((1,2-Q(2,3**k)),))
for k in range(4):
    B=3**k
    for d in range(k+1):
        q=3**d
        for eps in (1,-1):
            c=2 if eps==1 else 4
            alltwo.add(key([(1,2-Q(c+2*q,3*B)),(q*q-eps*q+1,Q(2,3*B))]))
exc=sorted(set(vals)-alltwo,key=lambda k:bounds(k)[0]); print('\nExact ternary census: 3^9 transforms on F_3^2; norms <=2:',len(vals))
print('Certified non-two-term values:',len(exc))
for k in exc:print(' ',str(k),' witness ',vals[k])
assert ((1,Q(5,3)),) in exc

# Core compression identity for an integral low-degree polynomial on the cube.
# z=parity*w; deleting coordinates on which w is constant reduces strength
# and mass by matching powers of two. Check a few actual Walsh/marginal arrays.
print('\nCore compression finite checks:')
for n in range(4,9):
    d=2; h=n-d
    w=lambda x: (x[0]-x[1])*(x[2]+x[3])+x[0]*x[1]
    z=[(-1)**sum(x)*w(x) for x in product((0,1),repeat=n)]
    z4=[(-1)**sum(x)*w(x)for x in product((0,1),repeat=4)]
    assert Q(sum(map(abs,z)),2**h)==Q(sum(map(abs,z4)),4)
    for a in range(2**n):
        if a.bit_count()<h:
            # product() indexes bits most significant first; weight invariant
            assert sum(c*(-1)**((i&a).bit_count())for i,c in enumerate(z))==0
    print(n,'->4; norm',Q(sum(map(abs,z)),2**h))
print('All checks passed.')
