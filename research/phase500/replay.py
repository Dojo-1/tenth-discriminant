from fractions import Fraction as F
from collections import Counter
def bounds(q,n=100):
    y=F(q-1,q+1)
    lo=2*sum(y**k/k for k in range(1,2*n,2))
    return lo,lo+2*y**(2*n+1)/((2*n+1)*(1-y*y))
a,b=bounds(13)[0],bounds(2)[1]
assert a>F(2564949,10**6) and b<F(693148,10**6)
p=F(1)
for k in range(1,13):
    p*=F((k+1)**(k+1),2*k**k)
assert p==F(13**13,2**12)
for S in range(1,42):
    for R in [28*S,28*S+1,28*S+27]:
        counts=Counter()
        for r in range(R):
            for s in range(S):
                k=max(r-(S-1+s),0)//(2*S)
                if 1<=k<=12:
                    counts[k,s]+=1
        assert len(counts)==12*S
        assert set(counts.values())=={2*S}
        assert sum(2*s*v for (k,s),v in counts.items())==24*S*S*(S-1)
S=12633602
gain=2*F(S-1,S)*F(25026561,10**6)/F(28000004,10**6)**2
assert gain>F(63843,10**6)
print("123 partitions OK",p,gain,float(gain),float(gain+F(25449,10**6)))
