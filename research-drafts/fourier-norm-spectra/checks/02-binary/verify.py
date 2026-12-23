"""Exact arithmetic consistency checks; these do not certify general proofs."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import comb
import random
rng=random.Random(20261127)

def subsets(m,minimum=2):
    return [a for a in range(1<<m) if a.bit_count()>=minimum]

def mixed(a):
    n=len(a)
    return sum((-1)**(n-mask.bit_count())*abs(sum(v for i,v in enumerate(a) if mask>>i&1)) for mask in range(1<<n))

def avg_coef(m):
    return (-1)**(m-1)*Fraction(2*comb(2*m-2,m-1),2**m)

sign_cases=0
for n in range(2,9):
    total=0; weighted=0
    for signs in product((-1,1),repeat=n):
        b=signs.count(-1)
        expected=0 if b in (0,n) else 2*(-1)**(n-1)*comb(n-2,b-1)
        v=mixed(signs)
        assert v==expected
        total+=v
        weighted+=mixed([a*3**i for i,a in enumerate(signs)])
        sign_cases+=1
    assert Fraction(total,2**n)==avg_coef(n)
    assert Fraction(weighted,2**n)==(-1)**(n-1)
print('Mixed-difference identities:',sign_cases,'sign vectors, including superincreasing weights: PASS')

class Alloc:
    def __init__(self): self.d=0
    def block(self,n):
        a=[1<<i for i in range(self.d,self.d+n)];self.d+=n;return a

def cube(masks,offset=0):
    a={offset:1}
    for u in masks:
        assert u and all(not(u&v) for v in masks if v!=u)
        a.update({x^u:-y for x,y in list(a.items())})
    assert len(a)==2**len(masks)
    return a

def add_cubes(cubes):
    z=Counter()
    for c in cubes: z.update(c)
    return z

def qvals(m,ss):
    return {I:sum(v for A,v in ss.items() if A&I==I) for I in subsets(m)}

def integral(m,h,ss):
    al=Alloc(); markers=[al.block(2) for _ in range(m)]
    blocks={A:al.block(v) for A,v in ss.items()}
    cubes=[]
    for i in range(m):
        a=[]
        for j,(x,y) in enumerate(markers): a.extend([x,y] if i==j else [x|y])
        for A,b in blocks.items():
            if A>>i&1: a+=b
        a+=al.block(h-len(a))
        assert len(a)==h
        cubes.append(cube(a))
    z=add_cubes(cubes)
    expected=m*2**h+sum(int(2**m*avg_coef(I.bit_count()))*2**q for I,q in qvals(m,ss).items())
    assert sum(abs(v) for v in z.values())==expected
    assert sum(z.values())==0
    # Verify integral transform divisibility at independently sampled dual points.
    for _ in range(10):
        f=rng.getrandbits(al.d)
        assert sum(v*(-1)**((f&x).bit_count()%2) for x,v in z.items())%2**h==0
    return expected

int_cases=0
for m,h,n in [(2,6,12),(3,9,12),(4,11,6)]:
    for _ in range(n):
        ss={A:rng.randrange(2) for A in subsets(m)}
        if m==4:
            # Limit overlaps to keep supports small in the finite tests.
            for A in list(ss): ss[A]*=rng.randrange(2)
        h1=max(h,m+1+max(sum(v for A,v in ss.items() if A>>i&1) for i in range(m)))
        integral(m,h1,ss);int_cases+=1
print('Integral signed-cube norm formulas and sampled Walsh divisibility:',int_cases,'instances: PASS')

def simple(m,h,ss):
    al=Alloc();pairs=list(combinations(range(m),2));mm=[[] for _ in range(m)];ofs=[0]*m
    for i,j in pairs:
        a,b,c=al.block(3)
        for k in range(m):
            if k==i: mm[k]+=[a|b,c]
            elif k==j: mm[k]+=[a,b|c]
            else: mm[k]+=[a|c,b];ofs[k]|=c
    marks=[cube(mm[i],ofs[i]) for i in range(m)]
    ratios={}
    for i,j in pairs:
        inter=marks[i].keys()&marks[j].keys()
        assert len(inter)==2**(2*len(pairs)-(2*m-3))
        v={marks[i][x]*marks[j][x] for x in inter};assert len(v)==1
        ratios[i,j]=v.pop()
    for i,j,k in combinations(range(m),3): assert not(marks[i].keys()&marks[j].keys()&marks[k].keys())
    signs=[1]+[-ratios[0,i] for i in range(1,m)]
    for i,j in pairs: assert signs[i]*signs[j]*ratios[i,j]==-1
    for (i,j),v in ss.items():
        b=al.block(v);mm[i]+=b;mm[j]+=b
    cubes=[]
    for i in range(m):
        mm[i]+=al.block(h-len(mm[i]));assert len(mm[i])==h
        cubes.append({x:signs[i]*v for x,v in cube(mm[i],ofs[i]).items()})
    z=add_cubes(cubes)
    assert max(map(abs,z.values()))<=1
    a=2*len(pairs)-(2*m-3)
    assert sum(map(abs,z.values()))==m*2**h-2*sum(2**(a+v) for v in ss.values())
    return z
simple_cases=0
for m,n in [(2,8),(3,8),(4,3)]:
    for _ in range(n):
        ss={p:rng.randrange(2) for p in combinations(range(m),2)}
        h=2*comb(m,2)+m+1
        simple(m,h,ss);simple_cases+=1
print('Simple signed-cube pair-cancellation formulas:',simple_cases,'instances: PASS')

# Check independent zeta-transform parameters on separated windows.
sep_cases=0
for m in (2,3,4):
    aa=subsets(m);q=len(aa);h=2**(q+12)
    delta=Fraction(1,2**(q+4));base={A:int(delta*h*2**j) for j,A in enumerate(aa)}
    coeff={I:int(2**m*avg_coef(I.bit_count())) for I in aa}
    n=2**q if q<=4 else 200
    choices=list(product((0,1),repeat=q)) if q<=4 else rng.sample(range(1<<q),n)
    values=set()
    for vv in choices:
        vv=tuple(vv>>i&1 for i in range(q)) if isinstance(vv,int) else vv
        ss={A:base[A]+vv[j] for j,A in enumerate(aa)}
        assert sum(ss.values())<=h//4
        val=sum(coeff[I]*(1<<v) for I,v in qvals(m,ss).items())
        assert val not in values;values.add(val)
    sep_cases+=n
print('Independent powers on separated parameter windows:',sep_cases,'distinct instances: PASS')

# A noninteger payload norm 3/2, mixed with one or two point masses.
# Coefficients (3,1,1,-1)/4 have integral transform.
payload_cases=0
for r in (2,3):
    for _ in range(4):
        al=Alloc(); marker=al.block(r);ss={A:rng.randrange(2) for A in subsets(r)}
        shared={A:al.block(v) for A,v in ss.items()}
        ds=[2+3*i for i in range(r)];h=max(ds)+r+4
        comps=[];weights=[];total=0
        for i in range(r):
            a,b=al.block(2)
            payload={0:3,a:1,b:1,a|b:-1} if i==0 else {0:4}
            factor=2**(ds[i]-2)
            weights.append(payload[0]*factor);total+=Fraction(sum(map(abs,payload.values())),4)
            masks=marker.copy()
            for A,bits in shared.items():
                if A>>i&1:masks+=bits
            masks+=al.block(h-ds[i]-len(masks));assert len(masks)==h-ds[i]
            points=[0]
            for b in masks: points += [x^b for x in points]
            comps.append({p^x:factor*v*(-1)**bool(x&marker[i]) for p,v in payload.items() for x in points})
        assert all(weights[i]>sum(weights[:i]) for i in range(1,r))
        z=add_cubes(comps)
        expected=total*2**h+sum(2**r*(-1)**(I.bit_count()-1)*min(weights[i] for i in range(r) if I>>i&1)*2**v for I,v in qvals(r,ss).items())
        assert sum(map(abs,z.values()))==expected
        payload_cases+=1
print('Noninteger-norm payload construction:',payload_cases,'instances: PASS')
print('All checks passed. Finite tests are not formal certification of general theorems.')
