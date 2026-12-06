#!/usr/bin/env python3
"""Finite reduced-form enumeration independent of the analytic sign bound."""
from collections import Counter
from math import gcd,isqrt
import json
from phase396 import forms, fundamental

def count_all(B):
    # Iterate reduced (a,b,c) in a different order from the per-d oracle.
    h=[0]*(B+1)
    for a in range(1,isqrt(B//3)+1):
        for b in range(-a,a+1):
            if b==-a:continue
            start=a+int(b<0)
            for c in range(start,(B+b*b)//(4*a)+1):
                if gcd(gcd(a,abs(b)),c)==1:h[4*a*c-b*b]+=1
    return h

def run():
    B=60421;counts=count_all(B);witnesses=Counter();maxima={};lists={}
    for d in range(1,B+1):
        if fundamental(d) and 1<=counts[d]<=10:
            h=counts[d];witnesses[h]+=1;maxima[h]=d;lists.setdefault(h,[]).append(d)
    assert lists[1]==[3,4,7,8,11,19,43,67,163]
    assert witnesses[2]==18 and maxima[2]==427
    # Every candidate with small h gets a second direct reduced-form enumeration.
    cross=0
    for h,ds in lists.items():
        for d in ds:
            assert len(forms(d))==h,(d,h);cross+=1
    # Additional deterministic high-class controls.
    import random
    rng=random.Random(396);high=0
    for d in rng.sample(range(3,B+1),500):
        if fundamental(d):assert counts[d]==len(forms(d));high+=1
    return {'B':B,'counts_exact_h':dict(sorted(witnesses.items())),'maxima_exact_h':dict(sorted(maxima.items())),'all_low_class_crosschecks':cross,'additional_random_fundamental_checks':high,'seed':396,'classification_outside_B_claimed':False}
if __name__=='__main__':print(json.dumps(run(),indent=2))
