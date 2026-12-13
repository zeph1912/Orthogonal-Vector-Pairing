"""Exact algebra checks for the priced recurrence in Appendix A. No numerical integration."""
import sympy as sp
from fractions import Fraction as Q
import sys


def check(label, value):
    assert sp.cancel(value) == 0, (label, sp.cancel(value))
    print(label, "OK")


def symbolic():
    a,b,p,q,t,v,k,l = sp.symbols('a b p q t v k l')
    A,B,theta=1-b,1-a,1-a-b
    dotk=k*(a*A*(1-k)/(1-t)-A*B*v/(1-v))
    dotl=l*(b*B*(1-l)/(1-v)-A*B*t/(1-t))
    def dot(z):
        return sum(sp.diff(z,x)*dx for x,dx in
                   [(t,A*t),(v,B*v),(k,dotk),(l,dotl)])
    X,Y=t*(1-v)/k,v*(1-t)/l
    C=A*B-a*A*t/(1-t)-b*B*v/(1-v)
    D,E=1-v-X,t-X
    f=a*t/(B*(1-t))+b*v/(A*(1-v))
    check('M and k derivatives',
          a*(A+A*t/(1-t))-A*B*v/(1-v)-a*A*k/(1-t)-dotk/k)
    check('X ODE',dot(X)-C*X-a*A*t*(1-v)/(1-t))
    check('Y ODE',dot(Y)-C*Y-b*B*v*(1-t)/(1-v))
    check('glue ODE',dot(X-Y-t+v)-C*(X-Y-t+v))
    check('interior gap ODE',dot(E)-C*E-t*v*(a*A/(1-t)+b*B/(1-v)))
    check('scalar root ODE',dot(D)/(A*B)-(1-f)*D+1)
    check('integrating factor derivative',(a*A*t/(1-t)+b*B*v/(1-v))/(A*B)-f)
    check('root integral derivative',dot(D)/(A*B)+D*(f-1)+1)
    check('radial derivative',
          -A*t*(1-q)-q*dotk+a*A*t*(1-q)+A*B*(t*(1-q)-q*k*v/(1-v))+
          q*a*A*k*(1-k)/(1-t))
    dotQ=A-A*B*v/(a*(1-v))-dotk/(a*k)
    check('envelope',
          -A+p*A/(1-t)+q*dotQ-A*(p-(1-t)*(1-q)-(1-k)*q)/(1-t))
    logw, logk, logl, logS, log1t, log1v = sp.symbols('logw logk logl logS log1t log1v')
    logt,logv=A*logw,B*logw
    P=logt-log1t
    aQ=a*logt+A*log1v-logk
    hp=logt-logv-log1t+logl
    hq=logv-logt-log1v+logk
    check('join Fp',a*(P-hp)-a*(logv-logl))
    check('join Fq',aQ+A*hq-b*(logt-logk))
    check('join intercept',-a*logt+a*(logt-logS)-A*(logv-logS)+A*B*logw-theta*logS)
    check('dual first log ratio',logt/A-a*logt/A-logv)
    check('dual second log ratio',(logk+aQ)/A-a*logt/A-log1v)
    check('global algebraic sign',A*(1-A)-B*(1-B)+(A-B)*theta)
    # h(r) = -r log r -(1-r)log(1-r), r=y^{-1/C}
    C,r,L,H=sp.symbols('C r L H') # L=log r and H=log(1-r)
    ent=-r*L-(1-r)*H
    dCr=-r*L/C
    check('parameter primitive', (1-r)*(H-C*dCr/(1-r))+ent)
    check('spatial primitive',(1-r)+C*r/C-1)
    check('ratio K', ((1-C)*r/(C*(1-r)))/ent -
          C*(1-C)/(C**2*L**2*(ent*(1/r-1)/L**2)))


def holder_integer():
    # A homogeneous rational test of the reverse inequality in the first segment.
    # t=w^A, v=w^B, w=u^n, k>0 free. For b=m/n, powers have denominator m.
    checked = equal = 0
    for n in range(3,9):
        for i in range(1,n-1):
            for m in range(1,n-i):
                # Choose powers so rational arithmetic suffices after raising to 1/b.
                for u in (Q(1,4),Q(2,3),Q(9,10)):
                    v=u**((n-i)*m)
                    # Factor first coordinate 1-q=1; normalize second coordinate kq/(1-q)
                    # to lambda*t*(1-v)/v. Then Hölder says
                    # [v+(1-v)*lambda]^(n/m) <= v+(1-v)*lambda^(n/m).
                    for z in (Q(0),Q(1,100),Q(1,2),Q(1),Q(2),Q(100)):
                        lam=z**m
                        lhs=(v+(1-v)*lam)**n
                        rhs=(v+(1-v)*z**n)**m
                        assert lhs <= rhs and ((lhs==rhs) == (z==1))
                        checked+=1
                        equal+=(lhs==rhs)
    print("rational reverse residual checks",checked,"equalities",equal)


if __name__=="__main__":
    assert __debug__
    print(sys.version.split()[0],"SymPy",sp.__version__)
    symbolic()
    holder_integer()
