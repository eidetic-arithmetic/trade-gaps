from itertools import combinations,product
from collections import Counter

def subspaces(n):
    for r in range(n+1):
      for piv in combinations(range(n),r):
        cells=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
        for bits in range(1<<len(cells)):
          rows=[1<<p for p in piv]
          for k,(i,j) in enumerate(cells):
            if bits>>k&1: rows[i]|=1<<j
          S=[0]
          for v in rows:S+= [u^v for u in S]
          free=[i for i in range(n) if i not in piv]
          for a in range(1<<len(free)):
            v=sum(((a>>i)&1)<<j for i,j in enumerate(free))
            yield [u^v for u in S]

def odd(x):
    if not x:return 0
    while x%2==0:x//=2
    return x

# D_j depends only on number of negatives (global sign ignored)
def diff(j,k):
    import math
    return sum((-1)**(j-a-b)*math.comb(k,a)*math.comb(j-k,b)*abs(b-a) for a in range(k+1) for b in range(j-k+1))
if __name__=='__main__':
    for j in range(2,9):
      D=[diff(j,k) for k in range(j+1)]
      parts=Counter();count=0
      for S in subspaces(j-1):
        parts[odd(sum(D[x.bit_count()] for x in S))]+=1;count+=1
      full=odd(sum(D[x.bit_count()] for x in range(1<<(j-1))))
      print(j,count,D,sorted(parts), 'full=',full, 'max=',max(map(abs,parts)),flush=True)
