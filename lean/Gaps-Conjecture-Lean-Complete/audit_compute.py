"""Exact independent calculations for the constructions and the finite table."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def moment(p, q):
    return Fraction(sum(comb(p, i) * comb(q, j) * abs(p - 2*i + 2*(q - 2*j))
                        for i in range(p+1) for j in range(q+1)), 2**(p+q))


def check():
    frontier = {(p,q):moment(p,q) for p in range(0,12,2) for q in range(3)
                if 2 < moment(p,q) < Fraction(5,2)}
    assert frontier == {(8,0):Fraction(35,16), (4,1):Fraction(9,4), (10,0):Fraction(315,128)}
    print("Rank t+2, possible weights and volumes:", frontier)
    for weights in [[1]*8, [2]+[1]*4, [1]*10]:
        r = len(weights)-1
        M = 2**(r-2)
        vals = {}
        for x in range(2**r):
            twice = weights[0] + sum(a*(-1 if x>>j&1 else 1) for j,a in enumerate(weights[1:]))
            assert twice%2==0
            vals[x] = (-1)**x.bit_count() * (twice//2)
        assert sum(v>0 or v<0 for v in vals.values()) > 2**(r-1)
        for mask in range(2**r):
            if mask.bit_count()<=r-2:
                assert sum(v for x,v in vals.items() if x&mask==mask)==0
        print("strength",r-2,"volume",sum(max(v,0) for v in vals.values()),
              "normalized profile", sorted((i,Fraction(f,M)) for i,f in Counter(map(abs,vals.values())).items() if i))
    upper=[(2,2,5,2),(6,1,5,2),(12,0,693,256),(8,1,175,64),
           (4,2,11,4),(14,0,3003,1024),(10,1,189,64),(6,2,95,32)]
    assert {(p,q):moment(p,q) for p in range(0,16,2) for q in range(3)
            if Fraction(5,2)<=moment(p,q)<3} == {(p,q):Fraction(a,b) for p,q,a,b in upper}
    signs = [[(-1)**((x & y).bit_count()) for y in range(4,16)] for x in range(16)]
    costs = Counter()
    for eps in product((-1,1),repeat=12):
        raw = [2+sum(c*d for c,d in zip(row,eps)) for row in signs]
        costs[sum(map(abs,raw))] += 1
    assert sum(costs.values())==4096 and min(costs)==40 and costs[40]==448
    print("Four-bit sections, unnormalized cost -> signing count:",sorted(costs.items()))
    for k in range(1,11):
        vals=[abs(k*a+k*b+c+d) for a,b,c,d in product((-1,1), repeat=4)]
        assert Fraction(sum(vals),16)==k+Fraction(1,2)
    print("Sharpness family agrees at k=1 through 10.")


if __name__ == '__main__':
    check()
