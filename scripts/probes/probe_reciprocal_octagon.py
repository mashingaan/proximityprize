"""Reciprocal octagon checks. Mikhail Izhutkin (@mashingaan)."""
from itertools import combinations
from math import prod


def check(p, n, j, sign):
    h = n // 4
    g = next(pow(i, (p-1)//n, p) for i in range(2, p)
             if pow(i, (p-1)//2, p) == p-1)
    H = {pow(g, j, p) for j in range(n)}
    assert len(H) == n
    a = pow(g, j*n//8, p)
    b, d = -pow(a, -1, p) % p, -a % p
    f = sign*a*a % p
    O = {x for x in H if pow(x, 8, p) != 1}

    def k(x):
        return -pow(x, -1, p) % p

    def t(x):
        return (x+k(x)) % p

    T = {t(x) for x in O}
    assert len(T) == 2*h-4 and k(b) == a and b*d % p == 1
    c = -b % p
    for x in O:
        assert ((x-b)*(k(x)-d)*(x+a)*(x-a)
                - d*d*(x-b)*(x-c)*(x-d)*(k(x)-b)) % p == 0
    r = h//2-1
    ev = {S: {z: prod(z-u for u in S) % p for z in T | {t(f)}}
          for S in combinations(sorted(T), r)}
    tested = found = 0
    for A, av in ev.items():
        for B, bv in ev.items():
            if not set(A).isdisjoint(B):
                continue
            tested += 1
            alpha = (f-d)*bv[t(f)]*pow((f-b)*av[t(f)], -1, p) % p

            def norm(z):
                u, v = alpha*av[z], bv[z]
                return ((b*b-1-b*z)*u*u+(b+d)*z*u*v+(d*d-1-d*z)*v*v) % p

            def unit(x):
                return ((x-b)*alpha*av[t(x)]-(x-d)*bv[t(x)]) % p == 0

            assert norm(t(f)) == 0
            remaining = T.difference(A, B)
            hit = all(norm(z) == 0 for z in remaining)
            direct = all(unit(x) != unit(k(x)) for x in O if t(x) in remaining)
            assert hit == direct
            if hit:
                assert sum(unit(x) for x in O) == h-2
                found += 1
    return tested, found


for prime, size in [(17,16),(97,16),(97,32),(193,32)]:
    counts = [check(prime, size, j, sign) for j in (1,3,5,7) for sign in (-1,1)]
    assert set(counts) == {((12 if size == 16 else 18480), 0)}
    print(prime, size, sum(k for k,_ in counts), "ordered choices, no solutions")

n = 2**30
p = n*(2**128+192)+1
g = pow(3, (p-1)//n, p)
assert pow(g,n//2,p) == p-1
m = n//2-3
for j in (1,3,5,7):
    a = pow(g,j*n//8,p)
    b,d = -pow(a,-1,p) % p, -a % p
    # Compare rational maps after clearing denominators. Degree at most four.
    for x in range(2, 7):
        assert ((x-b)*(1+d*x)*(x*x-a*a)
                -d*d*(x*x-b*b)*(x-d)*(1+b*x)) % p == 0
        # D(X) = (X^n-1)(X^2-a^2)/(X^8-1), up to a constant.
        # Check the residual quadratic after transforming the common factor.
        assert (1-a*a*x*x + d*d*(x*x-b*b)) % p == 0
    assert (b*d-1) % p == 0 and m % 2 == 1
print("Production grid identities checked for all four choices of a")

