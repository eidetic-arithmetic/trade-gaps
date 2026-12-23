"""Finite checks for the nonbinary counting paper.
Exact Taylor coefficient checks use Fraction.  All numerical phase sums and
separation checks use high precision; they illustrate, not certify, the proofs.
Requires Python 3 and mpmath.
"""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict
import mpmath as mp


def subsets(r, minimum=1):
    return [I for n in range(minimum, r+1) for I in combinations(range(r), n)]


def binhalf(n):
    z = Fraction(1)
    for j in range(n):
        z *= Fraction(1,2)-j
        z /= j+1
    return z


def coeff(l, sig, n):
    return sum((binhalf(j)*binhalf(n-j)*sig**n for j in range(n+1)
                if (2*j-n) % l == 0), Fraction(0))

nexact = 0
for p,a in [(3,3),(5,2),(7,2)]:
    families = [(p**j,sig) for j in range(1,a+1) for sig in [-1,1]]
    for l,sig in families:
        assert coeff(l,sig,1) == 0
        assert coeff(l,sig,2) == Fraction(1,4)
        nexact += 2
    for (l,sig),(k,tau) in combinations(families,2):
        for n in range(min(l,k)):
            assert coeff(l,sig,n) == coeff(k,tau,n)
            nexact += 1
        assert coeff(l,sig,min(l,k)) != coeff(k,tau,min(l,k))
        nexact += 1
print('Exact Taylor coefficient checks:', nexact)

mp.mp.dps = 100

def roots(l):
    return [mp.exp(2*mp.pi*mp.j*k/l) for k in range(l)]

def mean_norm(amplitudes, rs):
    if not amplitudes:
        return mp.mpf(0)
    # independent phases: divide by first phase
    if len(amplitudes) == 1:
        return abs(amplitudes[0])
    n=len(amplitudes)-1
    return mp.fsum(abs(amplitudes[0]+sum(a*z for a,z in zip(amplitudes[1:],zs)))
                   for zs in product(rs, repeat=n))/len(rs)**n

def interaction(I, amps, rs):
    return mp.fsum((-1)**(len(I)-n)*mean_norm([amps[i] for i in J],rs)
                   for n in range(1,len(I)+1) for J in combinations(I,n))

# Compare the mixed difference formula to an actual sum on a small ambient
# product group. Every variable block is a single coordinate; marker phases
# are independent. A fixed complex payload can be zero at the origin.
ndirect=0
for N,l,p in [(3,3,3),(4,4,2),(6,3,2)]:
    rs=roots(l)
    marks=list(product(range(l),repeat=3))
    active=[{0,1,3},{1,2,4},{0,1,2}]
    dims=[len(x) for x in active]
    for vals in [(mp.mpf(1),)*3, (mp.j,mp.mpf(0),mp.mpf(2)),(1+mp.j,-1+2*mp.j,mp.mpf(2))]:
        # arbitrary complex payloads here test the pointwise identity only
        actual=mp.mpf(0)
        for point in product(range(p),repeat=5):
            permitted=[i for i in range(3) if all(point[j]==0 for j in range(5) if j not in active[i])]
            if not permitted: continue
            actual += mp.fsum(abs(sum(vals[i]*rs[u[i]]/p**dims[i] for i in permitted)) for u in marks)/l**3
        predicted=sum(abs(v) for v in vals)
        for I in subsets(3,2):
            dim=len(set.intersection(*(active[i] for i in I)))
            predicted += p**dim*interaction(I,[v/p**d for v,d in zip(vals,dims)],rs)
        assert abs(actual-predicted)<mp.mpf('1e-90')
        ndirect+=1
print('Direct finite group intersection identities:', ndirect)

# Check all independently varied one-bit parameter boxes in a finite analogue
# of the asymptotic construction. Distinctness is numerical at high precision.
# The proof in the paper, not these tests, certifies arbitrary scale.
for primes,l in [((3,),3),((2,),4),((5,),5),((2,3),3)]:
    mp.mp.dps=1400
    rs=roots(l); r=3; A=subsets(r,2); refs=[(0,1),(1,2)]
    ordered=[I for I in A if I not in refs]+refs
    weights={I:2**j for j,I in enumerate(ordered)}
    H=64; D=14; B=sum(weights.values())+3
    q=len(A); s=len(primes)
    def rec(v):
        return mp.mpf(1)/mp.fprod(p**k for p,k in zip(primes,v))
    @lru_cache(None)
    def coeffs(d):
        ds=[d[i*s:(i+1)*s] for i in range(r-1)]
        out={}
        for I in A:
            last=max(I)
            amps=[mp.mpf(0)]*r
            for i in I:
                v=tuple(sum(ds[j][k] for j in range(i,last)) for k in range(s))
                amps[i]=1/rec(v)
            out[I]=interaction(I,amps,rs)
        return out
    norms=[]
    for bits in product(range(2),repeat=s*(q+r-1)):
        shared={I:tuple((weights[I]*H if k==0 else 0)+bits[i*s+k] for k in range(s)) for i,I in enumerate(A)}
        ds=tuple((D if k==0 else 0)+bits[q*s+i*s+k] for i in range(r-1) for k in range(s))
        ks=[tuple(B*H if k==0 else H for k in range(s))]
        for i in range(r-1):ks.append(tuple(ks[-1][k]+ds[i*s+k] for k in range(s)))
        assert all(ks[i][k]>=sum(shared[J][k] for J in A if i in J) for i in range(r) for k in range(s))
        cs=coeffs(ds)
        # sum only the deficit, avoiding loss of precision from adding 3
        val=mp.fsum(rec(tuple(ks[max(I)][k]-sum(shared[J][k] for J in A if set(I)<=set(J)) for k in range(s)))*cs[I] for I in A)
        assert val<0
        norms.append(val)
    norms.sort();mind=min(b-a for a,b in zip(norms,norms[1:]))
    assert mind>mp.mpf('1e-1300')
    print(f'Independent scale box primes={primes}, phase={l}: {len(norms)} distinct values; min log10 separation={float(mp.log10(mind)):.3f}')

mp.mp.dps=240
for p,a,h in [(3,2,35),(5,2,26),(7,1,24)]:
    all_rs={p**i:roots(p**i) for i in range(1,a+1)}
    vals=[]
    for k in range(6,h+1):
        for d in range(6,k+1):
            z=mp.mpf(p)**(-d)
            for l,rs in all_rs.items():
                for sig in [-1,1]:
                    # comparing phase families at fixed ratio can need precision
                    loss=mp.mpf(p)**(-(k-d))*(1+z-mean_norm([1,sig*z],rs))
                    vals.append(loss)
    # very high phase orders become indistinguishable at this numerical
    # precision, so test small phase orders analytically by exact series above
    # and verify the observed leading common expansion for all finite families.
    for l,rs in all_rs.items():
        for d in [4,6,10]:
            z=mp.mpf(p)**(-d)
            for sig in [-1,1]:
                av=mean_norm([1,sig*z],rs)
                assert abs(av-1-z*z/4)<z**3
    if p==3 and a==2:
        vals.sort()
        # h=35 and ell=9 can produce differences smaller than 10^-160,
        # still well resolved at 240 decimal digits.
        assert all(b>a for a,b in zip(vals,vals[1:]))
        print('Odd prime-power phase count example:',len(vals),'distinct losses')
    print(f'Uniform phase expansion checked for p={p}, a={a}')
print('All finite checks passed.')
