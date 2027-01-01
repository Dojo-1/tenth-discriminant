"""Independent exact controls for the two counts and normalized credit."""
from fractions import Fraction as F

for s in range(1, 49):
    for k in range(s + 1):
        for m in (1, 3):
            assert sum(2*m*max(k-(s-1-j), 0) for j in range(s)) == m*k*(k+1)
    for r in (28*s, 28*s+27):
        assert sum(i//s >= 8*s for i in range(r*s)) == (r-8*s)*s

# log(49) = 5 log(2) + log(49/32). Truncate the positive atanh series.
def lower(x):
    t = (x-1)/(x+1)
    return 2*sum(t**i/i for i in range(1, 16, 2))

assert 5*lower(F(2)) + lower(F(49, 32)) > F(389, 100)
gain = F(17, 10)*F(389, 100)/F(28000004, 1000000)**2
assert gain > F(843, 100000)
assert F(124820, 10**6)+F(843, 100000) == F(133250, 10**6)
assert F(517, 1000)*(112*7800000+111) <= 58*7800000
print("Counts OK. Conservative normalized credit >=", gain)
