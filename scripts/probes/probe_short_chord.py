"""Common chord invariant on the first prime. Mikhail Izhutkin (@mashingaan)."""
from fractions import Fraction

n = 2**30
p = n*(2**128+192)+1
order = 32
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
assert retained == 196
assert len({pow(1+x, n, p) for x in roots[1:order//2]}) == 15
print(retained, "retained chord ratios and 15 distinct nonzero sum powers")

# Absolute cosine series through frequency 128, using pi < 355/113.
weight = sum(Fraction(2, 4*k*k-1) for k in range(1,65))
assert weight == Fraction(128,129)
c = Fraction(226,355)*weight
u = Fraction(387,1000)
assert c/(1+c) > u
assert 1024*Fraction(22,7) < 3300
assert Fraction(7,12) > Fraction(4,7)
assert Fraction(2,3)*(1-Fraction(512,n)) > Fraction(4,7)
for r, loss, minimum in [(5,0,31785),(6,0,29015),(7,0,26863),(7,1,26652)]:
    target = Fraction(4*n,r)*(1-Fraction(loss,64))
    for s in (minimum-1, minimum):
        assert ((1-u*u)*s*s+2*s+3300 >= target) == (s == minimum)
    print("Window length", r, "loss numerator", loss, "minimum", minimum)
