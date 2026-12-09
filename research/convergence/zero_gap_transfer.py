"""Conditional corollaries of Mira Cairn paper 1, (C1), and Hadamard.
No numerical zero searches; exact threshold comparisons and directed examples.
"""
from fractions import Fraction as F
from ideal_character_bridge import I, DN, D


def threshold_controls():
    # e>8/3 by summing through 1/4!, and e<11/4 by a geometric tail.
    partial=1+F(1)+F(1,2)+F(1,6)+F(1,24)
    assert partial>F(8,3) and partial+F(1,120)/(1-F(1,6))<F(11,4)
    assert F(11,4)<3 and F(11,4)**20<10**9
    # log 101<19/4, log 2001<8.
    assert F(8,3)**19>101**4 and F(8,3)**8>2001
    # t -> (42.01+2 log(100t+1))/t decreases for t>0,
    # since numerator >42 and t times derivative <2.
    upper1=1+F(4201,100)+2*F(19,4)
    upper20=1+(F(4201,100)+16)/20
    assert upper1<53 and upper20<4
    assert F(1,53)-F(1,100)>F(1,160)
    assert F(1,4)-F(1,100)==F(6,25)
    print('PASS: rational comparisons for all q>=3 and q>=10^9')
    print('denominator caps:',upper1,upper20)
    print('uniform scaled gaps >',F(1,53)-F(1,100),F(6,25))


def gap(t,choice):
    """Lower bound for (1-beta)t, not a computed real zero.
    Given t>1, choose u<=1/4 and apply the C1-derived derivative bound.
    """
    t=I.make(t);assert t.lo>1
    u=1/(100*t) if choice=='fixed' else 1/(t*t)
    assert u.hi<=D('0.25')
    U=t+t*u+2*(1+1/u).ln()+42
    return t/U-t*u


def main():
    threshold_controls()
    for t in (D('1.1'),D('20'),D('100'),D('1000'),D('10000')):
        f=gap(t,'fixed');assert f.lo>0
        if t>=2:
            g=gap(t,'shrinking');print('t=',t,'fixed=',f.show(),'shrinking=',g.show())
        else:print('t=',t,'fixed=',f.show())
    # As t tends to infinity, choosing u=t^-2 yields denominator/t -> 1
    # and t*u -> 0. Hence liminf (1-beta) log(q)>=1, conditional on C1.
    print('PASS: directed scalar illustrations; no zero search or new proof of C1')

if __name__=='__main__':main()
