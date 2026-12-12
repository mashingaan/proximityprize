"""Octagon exclusion for the first prime. Mikhail Izhutkin (@mashingaan)."""
from fractions import Fraction as F
from math import isqrt

n, s = 2**30, 26592
P, C = F(37953, 100000), F(6366, 10000)
assert F(n//4-2*s, s*s) > P
assert F(85, 100)**2 + F(15, 100)**2 < 2*P
assert F(1, 2) + F(508, 1000)**2 < 2*P
assert F(85, 100)*F(508, 1000) > F(43, 100)
assert 2/F(355, 113)*(1-F(1, n//8-1)) > C


def upper_root(q):
    scale = 10**6
    m = isqrt(q.numerator*scale**2 // q.denominator)
    return F(m + (m*m*q.denominator < q.numerator*scale**2), scale)


def exclude(a, b, h, depth=0):
    """Cover the closed square with lower corner (a,b) and side h."""
    x, y, e = a+h, b+h, 1-a-b
    if e < 0 or x < F(43, 100):
        return 0, depth-1
    r = max(e*e, 2*y*e)
    if x*x+r < P or 2*x*y+e*e < P:
        return 1, depth
    if a*b:
        u = upper_root((x*x+2*r-P)/(a*a))
        v = (2*x*y+2*e*e-P)/(2*a*b)
        low = C*(1-u)
        if low > u or (low > 0 and
                        max(u+v, low+u*v/low) < C*(1-v)):
            return 1, depth
    if depth >= 20:
        raise ArithmeticError((a, b, h))
    children = [exclude(i, j, h/2, depth+1)
                for i in (a, a+h/2) for j in (b, b+h/2)]
    return 1+sum(k for k, _ in children), max(d for _, d in children)


result = exclude(F(0), F(0), F(1))
assert result == (3285, 13)
print("Octagon excluded. Boxes and maximum depth", result)
