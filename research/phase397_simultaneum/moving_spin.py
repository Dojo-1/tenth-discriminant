#!/usr/bin/env python3
"""Exact rational moving-frame covariance on the 3-strand occupation fiber."""
from fractions import Fraction as F
from itertools import product
import json
from simultaneum import check, parity_clifford

bits=list(product((0,1),repeat=3));n=len(bits)
def I():return tuple(tuple(F(i==j) for j in range(n)) for i in range(n))
def tr(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
def add(A,B):return tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(A,B))
def scale(q,A):return tuple(tuple(q*a for a in row) for row in A)
def diag(xs):return tuple(tuple(F(xs[i]) if i==j else F(0) for j in range(n)) for i in range(n))
def rotation(i,j,q):
    A=[list(row) for row in I()];a=(1-q*q)/(1+q*q);b=2*q/(1+q*q)
    A[i][i]=A[j][j]=a;A[i][j]=-b;A[j][i]=b
    return tuple(map(tuple,A))
def frame(t,u):
    outer=mm(rotation(0,1,t),rotation(2,7,t/2))
    inner=mm(rotation(1,5,u+t),rotation(3,6,u-t))
    return mm(outer,inner)
def push(B,A):return mm(mm(tr(B),A),B)
def gamma(j):
    cols=[]
    for b in bits:
        sign=(-1)**sum(b[:j]);c=tuple(x^(i==j) for i,x in enumerate(b))
        cols.append(tuple(F(sign if x==c else 0) for x in bits))
    return tr(tuple(cols))
def run():
    parity_clifford() # Ground the parity operator in the actual field D=-15.
    P=diag([sum(b)%2==0 for b in bits]);N=[diag([b[j] for b in bits]) for j in range(3)]
    G=[gamma(j) for j in range(3)]
    xs=[(F(0),F(0)),(F(1,7),F(1,9)),(F(2,7),F(2,9)),(F(3,7),F(1,3)),(F(4,7),F(4,9))]
    prev=None;local=transport=0
    for t,u in xs:
        B=frame(t,u);check(mm(tr(B),B)==I(),'orthogonal')
        p=push(B,P);ns=[push(B,a) for a in N];gs=[push(B,g) for g in G]
        # Symbolic prime clock: all coefficient operators N_j are preserved,
        # so any real combination H=sum log(p_j)N_j is preserved too.
        C=I()
        for a in ns:C=mm(C,add(I(),scale(-2,a)))
        check(p==scale(F(1,2),add(I(),C)) and mm(p,p)==p,'global class projector');local+=2
        for a in ns:check(mm(p,a)==mm(a,p),'commutes with each clock');local+=1
        for i,g in enumerate(gs):
            check(mm(g,g)==I() and mm(g,C)==scale(-1,mm(C,g)),'Clifford and class flip');local+=2
            for h in gs[i+1:]:check(mm(g,h)==scale(-1,mm(h,g)),'Clifford anticommutator');local+=1
        ops=[p]+ns+gs
        if prev is not None:
            oldB,oldops=prev;T=mm(tr(B),oldB)
            for old,new in zip(oldops,ops):check(mm(mm(T,old),tr(T))==new,'transport');transport+=1
        prev=B,ops
    # Hostile: rotate the state but freeze the observer. |000> remains principal
    # only when the class projector travels with the moving frame.
    R=rotation(0,1,F(1,2));p=push(R,P);v=tuple(row[0] for row in tr(R))
    obs=lambda A:sum(v[i]*A[i][j]*v[j] for i in range(n) for j in range(n))
    check(obs(p)==1 and obs(P)==F(9,25),'frozen observer')
    return {'dimension':n,'epochs':len(xs),'local_operator_checks':local,'cross_epoch_operator_checks':transport,'frozen_observer_principal_weight':'9/25','covariant_observer_principal_weight':'1','scope':'exact flat gauge control; no nontrivial holonomy or physical quantum claim'}
if __name__=='__main__':print(json.dumps(run(),indent=2))
