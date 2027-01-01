"""Small exact checks for the unformalized column-scaling argument."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from operator import mul
from functools import reduce

def times(a,b,d):
    x,y=a
    u,v=b
    return (x*u-d*y*v,x*v+y*u)

def power(p,n,d):
    return reduce(lambda a,b: times(a,b,d),[p]*n,(1,0))

def jet(p,r,s,h,d):
    x,y=p
    a,b=times(power(p,r-h,d),power((x,-y),s,d),d)
    f=factorial(r)//factorial(r-h)
    return (f*a,f*b)

def det(a):
    if not a:
        return 1
    return sum((-1)**j*v*det([row[:j]+row[j+1:] for row in a[1:]])
               for j,v in enumerate(a[0]))

def gram(rows,weights):
    return [[sum(x*y*w for x,y,w in zip(a,b,weights)) for b in rows] for a in rows]

def check():
    assert F(19,1000)+F(1,1024)<F(1,50)
    assert 50**49>2*49**49
    assert 25*7800000**2>49*10*2748
    for d in [2,3,7]:
        points=[(3,0),(-3,0),(1,1),(0,-1)]
        labels=[(8,0),(10,1),(9,2)]
        rows=[[v for h in range(3) for p in points for v in jet(p,r,s,h,d)]
              for r,s in labels]
        weights=[2,2*d]*12
        selected=set(range(16,20))
        shrunk=[F(w,1024) if j in selected else w for j,w in enumerate(weights)]
        g=gram(rows,weights)
        small=gram(rows,shrunk)
        for i in range(len(rows)):
            mass=sum(weights[j]*rows[i][j]**2 for j in selected)
            assert small[i][i]==g[i][i]-F(1023,1024)*mass
        assert 0<det(g)<=1024**len(selected)*det(small)
        # Reconstruct both determinants by Cauchy-Binet.
        for ww,gg in [(weights,g),(shrunk,small)]:
            assert det(gg)==sum(det([[row[j] for j in js] for row in rows])**2*
                                reduce(mul,(ww[j] for j in js),1)
                                for js in combinations(range(len(ww)),len(rows)))
    # Omitting the column cost fails even on a two-dimensional identity.
    assert det([[1,0],[0,1]])>det([[F(1,1024),0],[0,1]])
    print('3 weighted Gram examples, 6 minor expansions and negative control passed')

if __name__=='__main__':
    check()
