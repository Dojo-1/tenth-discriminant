"""Exact controls for grading by derivative depth. Run from repository root."""
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase520'))
from transport import det, gram

def verify(s):
    k=s//6
    benefit=20*s*s*k
    charge=58*s*k*(k+1)
    assert 10*(benefit-charge)>=17*s**3
    for b in range(3,13):
        for t in (0,s//3,s//2,s//2+1,s-1):
            a=max(1,s//3,t)
            p=min(3*b,b*s//a)
            assert 7*(17*s//64)<=p*a+1
    return benefit-charge

def controls():
    for k in range(1,5):
        h=list(range(k+2))
        w=[max(0,k-j) for j in h]
        assert sum(w)==k*(k+1)//2
        assert all(j+e>=k for j,e in zip(h,w))
        assert not all(j+e>=k for j,e in zip(h,w[::-1]))
        f=[[1 if i==j else 0 for j in h] for i in h]
        scaled=[Fraction(1,49**e) for e in w]
        assert det(gram(f,[1]*len(h)))==49**sum(w)*det(gram(f,scaled))
        assert 49**(sum(w)-1)*det(gram(f,scaled))<1
    for s in range(7800000,7800006):
        print(s,verify(s))
    print('Exact endpoint exponent',verify(7800000))
    print('Upper endpoint exponent',verify((173**4-1)//112))

if __name__=='__main__':
    controls()
