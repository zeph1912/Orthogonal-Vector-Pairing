"""Check the two-bit AL partition and its symmetrization without floats."""
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as F
from math import comb
C=[((0,1,2,3),(0,)),((0,),(1,2,3)),((1,),(2,)),((2,),(1,))]

def test(gates,d):
    n=1<<d
    z=Counter((x,y) for L,R in gates for x in L for y in R)
    assert all(z[x,y]==int(x&y==0) for x in range(n) for y in range(n))
    return [[sum(x in g[s] for g in gates) for x in range(n)] for s in (0,1)]

def exact():
    print('C incidence degrees',test(C,2))
    assert test(C,2)==[[2,2,2,1],[1,2,2,1]]
    def cat(U,V):return tuple(x+4*y for x in U for y in V)
    Z=[(cat(L,S),cat(R,T)) for (L,R),(T,S) in product(C,repeat=2)]
    logs=[]
    for side in test(Z,4):
        assert all(z in [1,2,4] for z in side)
        logs.append([z.bit_length()-1 for z in side])
    # Equality of degree <=4 polynomials by five rational evaluations.
    for t in range(5):
        p=F(t,4);q=1-p
        for table in logs:
            assert sum(q**(4-i.bit_count())*p**i.bit_count()*a for i,a in enumerate(table))==q*q+4*p*q
        assert F(4,3)-(q*q+4*p*q)==3*(q-F(2,3))**2
    assert F(126,100)**3>2 and F(1155,1000)**2>F(4,3)
    print('C tensor transpose full 16 x 16 and both polynomial identities PASS')
    # Exhaust the first-jointly-good rule on all possible success bits.
    for m in range(1,9):
        for lr in product(range(4),repeat=m): # high bit left, low bit right
            accept=[j for j,pair in enumerate(lr) if pair==3]
            owners=[j for j,pair in enumerate(lr) if pair==3 and
                    all((not r&2) or (r&2 and not r&1) for r in lr[:j])]
            assert owners==accept[:1]
    print('all first-success patterns for 1 to 8 trials PASS')
if __name__=='__main__':
    assert __debug__
    exact()
