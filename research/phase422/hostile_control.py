#!/usr/bin/env python3
"""Synthetic odd mean-zero period with positive mean of partial sums but negative L(7/8)."""
from uniform_abel import Uniform,Powers,P
from resolvent_sign import abel
import json

def run():
    d=64;period=[0]*d;period[0]=1
    for n in range(2,11):period[n-1]=-1
    for n in range(11,d//2):period[n-1]=1
    for n in range(1,d//2):period[d-n-1]=-period[n-1]
    assert sum(period)==0 and all(period[n-1]==-period[d-n-1] for n in range(1,d))
    u=Uniform(d,period,Powers(2*d));lo,hi,k=abel(d,period)
    assert u.mu==56 and hi<0
    assert not u.cover('raw') and not u.cover('abel')
    return dict(period_length=d,mean_numerator=u.mu,abel_interval_scaled=[lo,hi],scale=P,periods=k,raw_pass=False,grouped_pass=False,nodes=dict(u.C),failure=u.fail)

if __name__=='__main__':print(json.dumps(run(),indent=2))
