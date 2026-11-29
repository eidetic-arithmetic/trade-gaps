"""Exact, independent finite checks of the new moment proof.
Not a Lean certificate. Eight-point normalized supports can be exhausted in
rank <=6 when their XOR is zero: translate a point to zero and choose a basis.
"""
from itertools import combinations
from collections import Counter
from functools import reduce
from operator import xor

# All scalar inequalities used for bounding the unknown peak count K.
scalars = 0
for a in range(-40, 41):
    for K in range(4*abs(a), 181):
        assert 4*a*a <= (K+4)*abs(a)-K*(a%2)
        scalars += 1
print('Scalar square inequalities:', scalars)

# Exhaust all normalized affine-spanning 8-point sets with zero XOR.
# Translation, change of basis and unused coordinates preserve the normalized
# moments. Every such set has affine rank 3..6, since eight points satisfy a
# nontrivial affine dependence with all coefficients 1.
seen=Counter(); dense=Counter(); ratios=Counter()
for r in range(3, 7):
    N=1<<r
    fixed=(0,)+tuple(1<<j for j in range(r))
    other=[x for x in range(N) if x not in fixed]
    for tail in combinations(other, 7-r):
        B=fixed+tail
        if reduce(xor,B,0): continue
        seen[r]+=1
        W=[sum(1 if (a&x).bit_count()%2==0 else -1 for a in B) for x in range(N)]
        assert all(v%4==0 for v in W)
        z=[v//4 for v in W]
        L=sum(map(abs,z)); U=sum(v%2 for v in z); S=sum(v*v for v in z); T=sum(v**4 for v in z)
        c=Counter(a^b for a in B for b in B)
        assert sum(c.values())==64 and c[0]==8
        assert all(v>=2 for a,v in c.items() if a)
        assert sum(v*v for v in c.values())>=176
        assert sum(v**4 for v in W)==N*sum(v*v for v in c.values())
        assert S*16==N*8 and T==7*S-6*L
        # Compare normalized L and U with D=N/4, using integers only.
        if 2*L<N and 16*U>=7*N:
            assert 32*L==15*N
            dense[r]+=1
        if 2*L<N: ratios[(r,4*L,N)]+=1
print('All normalized eight-point supports with zero XOR:', dict(seen))
print('Dense subthreshold cases:', dict(dense))
print('Every dense case has normalized mass exactly 15/8.')
# More broadly, check fourth-moment bound for all 8-subsets of F_2^4,
# without imposing any integrality or parity constraint.
ct=0
for B in combinations(range(16),8):
    c=Counter(a^b for a in B for b in B)
    assert sum(v*v for v in c.values())>=176
    ct+=1
print('Unrestricted eight-point sets in dimension four:',ct)
# Check the mod-two subset inversion and complement-moment relation for all
# 3-bit binary tables; no reliance on the Lean implementation.
ct=0
for bits in range(256):
    u=[(bits>>x)&1 for x in range(8)]
    def sub(f):return [sum(f[x] for x in range(8) if x&s==x)%2 for s in range(8)]
    assert sub(sub(u))==u
    v=[u[x^7] for x in range(8)]
    assert sub(v)==[sum(u[x] for x in range(8) if x&(s^7)==s^7)%2 for s in range(8)]
    ct+=1
print('Binary Möbius/complement tables:',ct)
