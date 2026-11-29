"""Independent finite checks of the new construction and split arithmetic.
Not a proof of any universally quantified Lean statement."""

def walsh(xs):
    a = list(xs)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2*step):
            for j in range(i, i+step):
                x,y = a[j],a[j+step]
                a[j],a[j+step] = x+y,x-y
        step *= 2
    return a

def sign(x):
    return (-1)**x.bit_count()

def witness(t,j):
    k = t+1-j
    n = 2*k+j
    a = [0]*(1<<n)
    for x in range(1<<k):
        for u in range(1<<j):
            a[x | (u<<(2*k))] += sign(x)*sign(u)
            a[(x<<k) | (u<<(2*k))] -= sign(x)*sign(u)
    return a

def main():
    for z in range(-128,129):
        for b in (-1,0,1):
            if z%2 != b%2: continue
            p,q=(z+b)//2,(z-b)//2
            assert p+q==z and p-q==b
            assert abs(p)+abs(q)==abs(z)
            assert max(abs(p),abs(q))<=(abs(z)+1)//2
            if z%2: assert p%2 or q%2
    print('Multiplicity split: 385 scalar parity-compatible cases passed.')
    c=0
    for t in range(8):
        for j in range(t+1):
            a=witness(t,j)
            D=2**(t+1)
            L=sum(map(abs,a))
            assert L == 2*(D-2**j)
            assert sum(a)==0
            assert sum(x for x in a if x>0)==D-2**j
            assert max(map(abs,a))<=1
            W=walsh(a)
            assert all(x==0 for k,x in enumerate(W) if k.bit_count()<=t)
            assert all(x%D==0 for x in W)
            c+=1
    print(f'Signed-cube witnesses: {c} cases, all t=0..7 and 0<=j<=t, passed.')

if __name__=='__main__': main()
