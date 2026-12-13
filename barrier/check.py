"""Exact algebra checks and finite rational certificates for the zero-price case.

Run with Python 3 and SymPy 1.14.0. No optimizer or floating-point oracle.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
import sys
import sympy as sp


def symbolic():
    a, t, v, k, ell, q, p = sp.symbols("a t v k ell q p")
    b = 1 - a
    dotk = k * (a*a*(1-k)/(1-t) - a*b*v/(1-v))
    dotell = ell * (b*b*(1-ell)/(1-v) - a*b*t/(1-t))
    def dot(f):
        return sum(sp.diff(f, x)*dx for x, dx in
                   [(t, a*t), (v, b*v), (k, dotk), (ell, dotell)])
    def check(label, f):
        assert sp.cancel(f) == 0, label
        print("identity", label, "OK")
    X, Y = t*(1-v)/k, v*(1-t)/ell
    C = a*b - a*a*t/(1-t) - b*b*v/(1-v)
    D, E = X-Y-(t-v), t-X
    check("X ODE", dot(X) - C*X - a*a*t*(1-v)/(1-t))
    check("Y ODE", dot(Y) - C*Y - b*b*v*(1-t)/(1-v))
    check("join ODE", dot(D) - C*D)
    check("edge gap ODE", dot(E) - C*E - t*v*(a*a/(1-t)+b*b/(1-v)))
    ps, qs = 1-t/(v+X), X/(v+X)
    check("first segment join", 1-ps-t*(1-qs)-k*qs)
    check("second segment join", (1-qs-v*(1-ps)-ell*ps).subs(ell, v*(1-t)/(v+X-t)))
    check("log derivative of M", a*(a-b*v/(1-v)+a*t/(1-t)) - a*a/(1-t) + a*b*v/(1-v))
    dotA = a/(1-t)
    dotB = a - b*v/(1-v) - dotk/(a*k)
    check("stationarity", -a+p*dotA+q*dotB-a/(1-t)*(p-(1-t)*(1-q)-(1-k)*q))
    check("motion slack", -a*t*(1-q)-q*dotk + a*a*t*(1-q)
          +a*b*(t*(1-q)-q*k*v/(1-v)) + q*a*a*k*(1-k)/(1-t))
    check("integrand Jensen identity", (2+a*(b/a**2))/(1+a)-1/a)
    # At flat tilt k=tanh(d)/d and t=tanh(d)^2. Hӧlder slack is a square.
    p1 = 1-t*(1-q)-k*q
    check("flat reverse residual", t*(1-q)**2+k*k*q*q/(1-t)-(1-p1)**2
          - t*(p1-q)**2/(1-t))


@lru_cache(None)
def ent(n, m):
    """exp(H(n,m)) for nonnegative integer arguments."""
    assert 0 <= m <= n
    return Q(n**n, m**m * (n-m)**(n-m))


def finite(maxn):
    single = copies = boundary = negative = 0
    worst = Q(1)
    for n in range(1, maxn+1):
        for p in range(n+1):
            for q in range(n-p+1):
                for B in range(q,n+1):
                    for y in range(max(0,p+B-n), min(p,B-q)+1):
                        # Every feasible one-sided profile, with actual entropy costs.
                        L = ent(p,y)*ent(n-p,B-y)/ent(n-q,B-q)
                        assert L == ent(n,q)/ent(B,q)/ent(n,p)*ent(B,y)*ent(n-B,p-y)
                        negative += (L < 1)
                        single += 1
                        # Scale the second step by n-p to make x integral.
                        s = max(1,n-p)
                        for A in range(p,n+1):
                            x = s*y + (A-p)*(B-y)
                            assert max(0,s*(A+B-n)) <= x <= s*min(A,B)
                            assert max(0,x-s*(A-p)) <= s*y <= min(s*p,x)
                            L2 = (ent(s*p,s*y)*ent(s*(A-p),x-s*y)*
                                  ent(s*(n-A),s*B-x)/ent(s*(n-q),s*(B-q)))
                            assert L2 == L**s
                            for z in range(max(0,x-s*(B-q)),min(s*q,x-s*y)+1):
                                R = (ent(s*q,z)*ent(s*(B-q),x-z)*
                                     ent(s*(n-B),s*A-x)/ent(s*(n-p),s*(A-p)))
                                Rinner = ent(s*q,z)*ent(s*(B-q),x-z)/ent(s*(B-y),x-s*y)
                                gap = R/Rinner
                                assert gap >= 1
                                assert gap == ent(s*(n-B),s*A-x)/ent(s*(n-B-p+y),s*(A-p)-(x-s*y))
                                worst = max(worst, gap)
                                copies += 1
                                boundary += (p*q*(n-p-q)*x == 0)
    print("All integer scales n=1..%d" % maxn)
    print("one-sided profiles", single, "unclipped negative costs", negative)
    print("scaled simultaneous witnesses", copies, "boundary cases", boundary)
    print("max exp(scaled correction)", worst)


def base_certificates():
    # d chosen rational, exp(2d) > sum of first 41 Taylor terms.
    tests = [(1,20,26533,105994), (1,10,21819,110621), (3,20,18750,114372),
             (1,5,16319,117254), (1,4,14192,119173), (3,10,12201,119961)]
    for i,j,dd,bb in tests:
        d, base = Q(dd,10_000), Q(bb,100_000)
        e = sum((2*d)**r / factorial(r) for r in range(41))
        tanh_lower = (e-1)/(e+1)
        assert d**i < base**j * tanh_lower**(j-i)
        print("s=%s, d=%s, strict upper base %s" % (Q(i,j), d, base))


if __name__ == "__main__":
    assert __debug__
    print(sys.version.split()[0], "SymPy", sp.__version__)
    symbolic()
    finite(12)
    base_certificates()
