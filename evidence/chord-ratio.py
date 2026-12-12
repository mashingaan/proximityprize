"""Common chord invariant on the first prime. Mikhail Izhutkin (@mashingaan)."""
from fractions import Fraction

n = 2**30
p = n*(2**128+192)+1
order = 8192
g = pow(3, (p-1)//order, p)
assert pow(g, order//2, p) == p-1
roots = [pow(g, i, p) for i in range(order)]
chord = [(x+roots[-i]-2) % p for i,x in enumerate(roots)]
inverses = [pow(d, -1, p) for d in chord[1:order//2+1]]
retained = 0
for power in range(2, order//2+1):
    seen = set()
    for i, inverse in enumerate(inverses, 1):
        value = chord[i*power % order]*inverse % p
        if value in (0, 1):
            continue
        assert value not in seen, (power, i)
        seen.add(value)
    retained += len(seen)
assert retained == 16737280
u = Fraction(364,1000)
assert 25*u < 9 + 3*(1-u)**2/(32*u)
target = Fraction(4*n,7)*(1-Fraction(1,16384))
for s in (26592,26593):
    assert ((1-u*u)*s*s+2*s+112 >= target) == (s == 26593)
print(retained, "retained chord ratios, minimum support 26593")

# Nonzero equal sums in the ratio subgroup, modulo reorientation.
assert len({pow(1+x, n, p) for x in roots[1:order//2]}) == 4095
assert Fraction(7,12) > Fraction(4,7)
assert 32*Fraction(22,7) < 112
assert Fraction(2,3)*(1-Fraction(16,n)) > Fraction(4,7)
print("All 4095 nonzero pair sums separate ratio classes")
