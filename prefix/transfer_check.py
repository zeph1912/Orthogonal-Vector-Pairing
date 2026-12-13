"""Algebraic certificates for the prefix lemma and two headline exponents.
Supplementary checks, not a machine formalization of the whole proof.
"""
import sympy as sp
import json
from itertools import product
from fractions import Fraction as F
from roots import check,PATH,D,ln_ge1
from decision import bounds

def algebra():
    x,t,h,y,g,b=sp.symbols('x t h y g b')
    def zero(f):
        assert sp.expand(f)==0
    # Gradient step before clipping, and squared-distance savings at the two ends.
    z=x+h*g
    zero((t-x)**2-(t-z)**2+h**2*g**2-2*h*g*(t-x))
    zero((t-z)**2-t**2-(-z)*(2*t-z))
    zero((t-z)**2-(t-1)**2-(z-1)*(z+1-2*t))
    # A local branch joins equal gate-prefix sums, and no cross-term is lost.
    a,c,d,e=sp.symbols('a c d e')
    zero((a+c)*(d+e)-(a*d+c*d+a*e+c*e))
    for s in [0,1]: zero(s*x+(1-s)*y-(x if s else y))
    print('universal polynomial equalities: projection telescope, both end corrections, bilinear merge and two endpoints PASS')

def exact_trajectories():
    # Projected weights are state-dependent. Exercise ties, both clamps and
    # losses that alternate between the two sides. Use integers throughout.
    # State = i/12, eta=1/6, g in {-2,-1,0,1,2}.
    n=clamps=0
    for moves in product(range(-2,3), repeat=7):
        x=6; dl=dr=b=0
        for g in moves:
            dl+=(12-x)*g; dr-=x*g; b+=g*g
            y=x+2*g
            x=max(0,min(12,y))
            clamps+=int(y!=x)
            # t=0 or 1, initial distance 1/2 permits 12*(1/4)/(2 eta)=9.
            assert max(dl,dr)<=9+b
            n+=1
    print('exact trajectory prefixes',n,'active clamps',clamps,'PASS')

def headline():
    r=next(v for v in json.loads(PATH.read_text()) if v['c']=='1.5')
    t,(_,u)=check(r)
    v=F(1)-t+F(3,2)*u
    assert t==F('0.3655')
    assert v+F(1,10**9)<F('1.347113')
    assert u-t*F(2,3)+F(1,10**9)<ln_ge1(F('1.1741'))[0]/D[1]
    t=F('0.3034');u=bounds(t)[1]
    assert 1-t+F(3,2)*u+F(1,10**9)<F('1.262480')
    assert u-t*F(2,3)+F(1,10**9)<ln_ge1(F('1.1290'))[0]/D[1]
    # Elementarily certify the decision threshold.
    l,h=ln_ge1(F(3))
    deriv_lo=F(-1,3)+l/(2*D[1]);deriv_hi=F(-1,3)+h/(2*D[0])
    assert F('2.1779473736')<1/deriv_hi<1/deriv_lo<F('2.1779473737')
    print('strict thresholds for c=3/2 with slack and decision crossover PASS')

if __name__=='__main__':
    assert __debug__
    algebra();exact_trajectories();headline()
