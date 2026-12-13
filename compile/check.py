"""Exact tests for the finite-block compiler. Python 3.10+, no packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from construct import (block_size, buckets, compile_block, cuts,
                       drop_layer, masks, price8, root_up, stars)


def verify(block, pairs, decision):
    seen = Counter()
    for gates in block:
        assert gates
        for X, Y in gates:
            assert X and Y and len(X) == len(set(X)) and len(Y) == len(set(Y))
            seen.update(product(X,Y))
    assert set(seen) == pairs
    if not decision:
        assert max(seen.values()) == 1
    assert sum(map(len,block)) <= len(pairs)


def selection():
    # Both probabilities are strictly below one. Check every family and
    # degree constraint directly, independently of the conditional moments.
    n,p,q,m = 10,1,1,4
    D = comb(n-q,m)
    assert D > 8*n
    selected = buckets(n,p,q,m)
    assert len(selected)*D < 16*n*comb(n,m)+4*n*D
    for y in masks(n,q):
        assert any(w&y == y for w in selected)
    for x in masks(n,p):
        for j in range(m+1):
            count = sum((x & ~w).bit_count() == j for w in selected)
            bound = comb(p,j)*comb(n-p,m-j)
            assert count*D < 16*n*bound+4*n*D
    pairs = {(x,y) for x in masks(n,p) for y in masks(n,q) if not x&y}
    for reverse in (False,True):
        verify(drop_layer(n,p,q,m,stars,reverse),pairs,False)
    print('Selected buckets',len(selected),'of',comb(n,m),
          'at probability',F(8*n,D))
    n,p,q,t = 11,1,1,5
    D = comb(n-p-q,t-p)
    assert D > 8*n
    selected = cuts(n,p,q,t)
    assert len(selected)*D < 16*n*comb(n,t)+4*n*D
    for x in masks(n,p):
        assert sum(x&w == x for w in selected)*D < 16*n*comb(n-p,t-p)+4*n*D
        for y in masks(n,q):
            if not x&y:
                assert any(x&w==x and not y&w for w in selected)
    for y in masks(n,q):
        assert sum(y&w == 0 for w in selected)*D < 16*n*comb(n-q,t)+4*n*D
    print('Selected cuts',len(selected),'of',comb(n,t),
          'at probability',F(8*n,D))


def branches():
    t = 0
    for n in range(1,7):
        for p in range(n+1):
            for q in range(n-p+1):
                pairs = {(x,y) for x in masks(n,p) for y in masks(n,q) if not x&y}
                for rev in (False,True):
                    for m in range(1,n+1-(p if rev else q)):
                        verify(drop_layer(n,p,q,m,stars,rev),pairs,False)
                        t+=1
    print('All feasible one-sided layers through six bits',t)


def full():
    count = 0
    for n in range(1,9):
        pairs = {(x,y) for x in range(1<<n) for y in range(1<<n) if not x&y}
        assert len(pairs) == 3**n
        for i in range(5):
            t=F(i,4)
            for decision in (False,True):
                for m in ([isqrt(n)] if decision or n<7 else [isqrt(n),1]):
                    block=compile_block(n,F(1,3),t,decision,m=m)
                    verify(block,pairs,decision)
                    assert price8(block,F(1,3),t)>0
                    count+=1
    print('Complete blocks through eight bits',count)


def constants():
    for i in range(1,129):
        for j in range(1,i+1):
            xi=F(j,i)
            K=block_size(xi)
            m=isqrt(K)
            assert m**2==K
            # ceil(log2(K+1)) equals K.bit_length().
            assert 10*K.bit_length()+8 <= m*xi
    for t in range(1,13):
        for j in range(1,200):
            a=root_up(j,t)
            assert (a-1)**t < j <= a**t
    print('Integer sufficient-size and root checks PASS')


if __name__=='__main__':
    assert __debug__
    constants()
    selection()
    branches()
    full()
    print('PASS')
