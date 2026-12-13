"""Conditional-expectation block compiler for binary orthogonal vectors.

A block is a tuple of color classes. Each class is a tuple of gates (L, R)
where L and R are nonempty tuples of integer masks. Lower bits are processed
first. Construction materializes whole blocks, so only small examples are
practical. All choices use integer or rational arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm


def block_size(xi):
    """Sufficient K for a positive rational additive rate allowance in bits."""
    xi = Q(xi)
    if not 0 < xi <= 1:
        raise ValueError("xi must lie in (0,1]")
    M = -((-64) // xi)
    return (M * (M - 1).bit_length()) ** 2


@lru_cache(None)
def masks(n, p):
    return tuple(x for x in range(1 << n) if x.bit_count() == p)


def compress(x, w):
    v = 0
    i = 0
    while w:
        b = w & -w
        if x & b:
            v |= 1 << i
        w -= b
        i += 1
    return v


def select(n, candidates, objects, classes):
    """Select family members by keeping a conditional expectation below one.

    objects and classes are iterables of tuples of candidate indices. Each
    object has D possible witnesses. The count constraints include total
    width. For every class of C candidates the result contains fewer than
    2*pi*C+4*n members, pi=min(1,8*n/D).
    """
    assert n >= 1
    objects = tuple(objects)
    classes = tuple(classes)
    d = len(objects[0])
    assert d > 0 and all(len(obj) == d for obj in objects)
    if d <= 8 * n:
        return tuple(candidates)
    pi = Q(8 * n, d)
    rows = objects + classes
    containing = [[] for _ in candidates]
    for i, row in enumerate(rows):
        for j in row:
            containing[j].append(i)
    cut = len(objects)
    left = [len(row) for row in rows]
    used = [0] * len(rows)
    limits = [0]*cut + [4*n + (16*n*len(row)+d-1)//d for row in classes]

    @lru_cache(None)
    def missed(r):
        return (1-pi)**r

    @lru_cache(None)
    def moment(r, exponent):
        return (1+pi)**r * Q(2)**exponent

    def term(i):
        if i < cut:
            return missed(left[i]) if not used[i] else 0
        return moment(left[i], used[i]-limits[i])

    current = sum(term(i) for i in range(len(rows)))
    assert current < 1
    out = []
    for j, item in enumerate(candidates):
        # Difference of the conditional objectives under inclusion vs exclusion.
        delta = 0
        for i in containing[j]:
            left[i] -= 1
            e = term(i)
            delta += -e if i < cut else e
        choose = int(delta < 0)
        new = current + (choose-pi)*delta
        assert new <= current
        current = new
        if choose:
            out.append(item)
            for i in containing[j]:
                used[i] += 1
    assert current == sum(term(i) for i in range(len(rows))) < 1
    assert all(used[:cut])
    assert all(used[i] < limits[i] for i in range(cut, len(rows)))
    return tuple(out)


def witnessing(candidates, predicate):
    return tuple(i for i, w in enumerate(candidates) if predicate(w))


@lru_cache(None)
def buckets(n, p, q, m):
    """Selected retained sets of size n-m for a second-side drop."""
    choices = masks(n, n-m)
    objects = [witnessing(choices, lambda w: y & w == y)
               for y in masks(n, q)]
    classes = [tuple(range(len(choices)))]
    for x in masks(n, p):
        by_j = defaultdict(list)
        for i, w in enumerate(choices):
            by_j[(x & ~w).bit_count()].append(i)
        classes.extend(tuple(row) for row in by_j.values())
    return select(n, choices, objects, classes)


@lru_cache(None)
def cuts(n, p, q, t):
    """Selected t-bit cuts for a decision layer."""
    choices = masks(n, t)
    X, Y = masks(n, p), masks(n, q)
    objects = [witnessing(choices, lambda w: x & w == x and y & w == 0)
               for x in X for y in Y if x & y == 0]
    classes = [tuple(range(len(choices)))]
    classes.extend(witnessing(choices, lambda w: x & w == x) for x in X)
    classes.extend(witnessing(choices, lambda w: y & w == 0) for y in Y)
    return select(n, choices, objects, classes)


def root_up(N, T):
    """Ceiling of an integer T-th root."""
    assert N >= 1 and T >= 1
    l, r = 0, 1 << ((N.bit_length()+T-1)//T)
    while r-l > 1:
        mid = (l+r)//2
        if mid**T >= N:
            r = mid
        else:
            l = mid
    return r


def degrees(gates):
    return tuple(max(Counter(x for gate in gates for x in gate[s]).values())
                 for s in (0, 1)) + (len(gates),)


def price8(block, theta, tau):
    """Cost in eighths. Round each nonempty summand upward."""
    theta, tau = Q(theta), Q(tau)
    assert 0 <= theta <= 1 and 0 <= tau <= 1
    a, b = (1-theta)*tau, (1-theta)*(1-tau)
    T = lcm(a.denominator, b.denominator, theta.denominator)
    A, B, C = [int(v*T) for v in (a, b, theta)]
    total = 0
    for gates in block:
        l, r, w = degrees(gates)
        total += root_up(8**T*l**A*r**B*w**C, T)
    return total


def transpose(block):
    return tuple(tuple((R, L) for L, R in gates) for gates in block)


def stars(n, p, q):
    return (tuple(((x,), tuple(y for y in masks(n,q) if x & y == 0))
                  for x in masks(n,p)),)


def drop_layer(n, p, q, m, get, reverse=False):
    """Pull a child partition back under its unique owner map.

    get(s,u,v) returns the already constructed (s,u,v) layer.
    reverse=True drops from the first side, without changing the child prices.
    """
    if reverse:
        p, q = q, p
    family = buckets(n, p, q, m)
    owned = defaultdict(list)
    for y in masks(n,q):
        owned[next(w for w in family if y & w == y)].append(y)
    colors = defaultdict(list)
    for w, owners in owned.items():
        right = {compress(y,w): y for y in owners}
        left = defaultdict(list)
        for x in masks(n,p):
            left[compress(x,w)].append(x)
        for j in range(m+1):
            if not 0 <= p-j <= n-m-q:
                continue
            child = (transpose(get(n-m,q,p-j)) if reverse
                     else get(n-m,p-j,q))
            for i, gates in enumerate(child):
                for U,V in gates:
                    rows = tuple(x for u in U for x in left.get(u, ()))
                    cols = tuple(right[v] for v in V if v in right)
                    if rows and cols:
                        colors[j,i].append((cols,rows) if reverse else (rows,cols))
    return tuple(tuple(gates) for gates in colors.values())


def cut_layer(n, p, q, t):
    """Remove redundant cuts by retaining only those adding a pair."""
    seen, gates = set(), []
    for w in cuts(n,p,q,t):
        L = tuple(x for x in masks(n,p) if x & w == x)
        R = tuple(y for y in masks(n,q) if y & w == 0)
        pairs = {(x,y) for x in L for y in R}
        if not pairs <= seen:
            gates.append((L,R))
            seen.update(pairs)
    return (tuple(gates),)


def compile_block(K, theta, tau, decision=False, m=None):
    """Compile one circuit. The finite rate proof uses K=m^2 and m>=2.

    Other values are useful to exercise individual construction steps.
    """
    m = isqrt(K) if m is None else m
    assert 1 <= m <= K

    def score(block):
        return price8(block, theta, tau)

    tables = {}
    def get(n,p,q):
        return tables[n,p,q]

    sizes = [K] if decision else reversed(range(K, 0, -m))
    for n in sizes:
        for p in range(n+1):
            for q in range(n-p+1):
                if decision:
                    options = (cut_layer(n,p,q,t) for t in range(p,n-q+1))
                else:
                    options = [stars(n,p,q), transpose(stars(n,q,p))]
                    if min(p,q) > 2*m and p+q < n:
                        options.extend(drop_layer(n,p,q,m,get,rev)
                                       for rev in (False,True))
                tables[n,p,q] = min(options,key=score)
    return tuple(gates for p in range(K+1) for q in range(K-p+1)
                 for gates in get(K,p,q))


def compile_net(K, theta, denominator, decision=False, m=None):
    """Return a dict compatible with the projected query evaluator."""
    assert denominator >= 1
    return {i:compile_block(K,theta,Q(i,denominator),decision,m)
            for i in range(denominator+1)}
