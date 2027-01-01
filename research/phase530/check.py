"""Phase 530: exact non-scalar moving-frame negative controls.

Pure Python standard library. Research validation of basis-covariance only;
no implication for a class-number-one discriminant cutoff.
"""
from itertools import combinations


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in transpose(b)] for row in a]


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * a[0][j] * determinant([row[:j] + row[j+1:] for row in a[1:]]) for j in range(len(a)))


def gram(a):
    return matmul(transpose(a), a)


def minor(a, rows, cols):
    return determinant([[a[i][j] for j in cols] for i in rows])


def wedge_norm_sq(a,k):
    return sum(minor(a,rows,cols)**2
               for rows in combinations(range(len(a)),k)
               for cols in combinations(range(len(a[0])),k))


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


# 6-dimensional evaluation space and 4-dimensional coefficient lattice.
E = [[2,1,0,1],[0,2,1,0],[1,0,2,1],[1,1,1,3],[2,-1,1,0],[0,1,-1,2]]
G=gram(E)
# Two noncommuting unimodular frame transports, one non-unimodular.
U=[[1,1,0,0],[0,1,0,0],[0,0,1,1],[0,0,0,1]]
V=[[1,0,0,0],[1,1,0,0],[0,0,1,0],[0,0,1,1]]
W=[[2,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
assert matmul(U,V)!=matmul(V,U)
assert determinant(G)>0
assert determinant(G)==wedge_norm_sq(E,4)
for F in (U,V,matmul(U,V),matmul(V,U),W):
    H=matmul(transpose(F),matmul(G,F))
    assert determinant(H)==determinant(F)**2*determinant(G)
    assert determinant(H)==wedge_norm_sq(matmul(E,F),4)
assert determinant(matmul(transpose(W),matmul(G,W)))!=determinant(G)
assert trace(matmul(transpose(U),matmul(G,U)))!=trace(G)
print('PASS: full 4x4 trace-Gram congruence, 6x4 exterior-volume identity')
print('PASS: noncommuting frame order and non-unimodular Jacobian controls')
print('BASE: Gram determinant',determinant(G),'trace',trace(G))
print('LIMIT: identities alone produce no stronger arithmetic bound')
