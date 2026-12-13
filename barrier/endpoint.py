"""Enclose the derivative at zero and the counting crossover with rational arithmetic."""
from fractions import Fraction as Q

N = 164
lo = Q('0.694816538053796613561489')
hi = Q('0.694816538053796613579007')


def series(x):
    """Truncate the scalar equation. Its positive coefficients are at most 1."""
    value = sum(x**j/(2*j-1) for j in range(1, N+1))
    return value, value + x**(N+1)/(1-x)


def log_bounds(y):
    """Bounds for ln(y) via the first 36 odd terms in twice atanh."""
    assert 1 <= y <= 2
    z = (y-1)/(y+1)
    value = sum(2*z**(2*j+1)/(2*j+1) for j in range(36))
    return value, value + 2*z**73/(73*(1-z*z))


def check():
    assert 0 < lo < hi < 1
    assert series(lo)[1] < 1 < series(hi)[0]
    # D(x) is the derivative in lambda at 1/2, with x held fixed.
    lower, upper = -2*hi, -2*lo
    harmonic = Q(1)
    for j in range(2, N+1):
        harmonic += Q(1, j)
        coeff = 2*(harmonic-1-Q(1, 2*j-1))/(2*j-1)
        assert 0 < coeff < 2
        lower += coeff * lo**j
        upper += coeff * hi**j
    upper += 2*hi**(N+1)/(1-hi)
    assert lower < upper < 0
    # e'(0) = (-ln(x) - (1-x)*D(x))/(2 ln(2)).
    slope_lo = (log_bounds(1/hi)[0]-(1-hi)*upper)/(2*log_bounds(Q(2))[1])
    slope_hi = (log_bounds(1/lo)[1]-(1-lo)*lower)/(2*log_bounds(Q(2))[0])
    limits = [
        ("e'(0)", slope_lo, slope_hi, '0.49708736187120977685', '0.49708736187120977694'),
        ('1/e\'(0)', 1/slope_hi, 1/slope_lo, '2.01171881786664637693', '2.01171881786664637727'),
    ]
    for name, L, U, l, u in limits:
        assert Q(l) < L < U < Q(u)
        print(f'{l} < {name} < {u}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    check()
